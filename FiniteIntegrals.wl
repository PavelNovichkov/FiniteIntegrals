(* ::Package:: *)

(* ::Section:: *)
(*Header*)


(* :Title: FiniteIntegrals *)
(* :Context: FiniteIntegrals` *)
(* :Author: Pavel P. Novichkov *)
(* :Summary: Package for computing finite and O(epsilon) Feynman integrals. *)


(* ::Section:: *)
(*Begin package*)


BeginPackage["FiniteIntegrals`"];


(* Clear definitions from package symbols in public and private context. *)
ClearAll["`*","`*`*"];


(* ::Subsection:: *)
(*Public symbols*)


MP;
MP2;
FeynmanIntegral;
ToMomentum;
ToInvPropagator;
SymanzikPolynomial;
SetScale;
UnsetScale;
LandauEquations;
LandauSolutionsFeynman;
LandauSolutionsMomentum;
LandauSolutions;
ReducedDiagram;
ReducedDiagrams;
Soft;
Collinear;
Hard;
Unknown;
PinchSurfacesLineTypes;
PinchSurface;
PinchSurfaces;
PinchSurfaceRules;
DivergentPinchSurfaces;
LibbyStermanScaling;
UVDivergentSurface;
UVDivergentSurfaces;
UVFiniteSubspace;
IRFiniteNumerators;
IRFiniteSubspace;
EvanescentSubspace;
UpToRank;


$UseFiniteFlow = False;
$UseNewLandauEquationsSolver = False;
$UseNewKinematicRulesAlgorithm = True;


(* ::Section:: *)
(*Implementation*)


Begin["`Private`"];


(* TODO: Make these customizable with a function e.g. SetNotation[keywords]. *)
k = Global`k; (* external momentum *)
l = Global`l; (* loop momentum *)
s = Global`s; (* Mandelstam variable *)
a = Global`a; (* Schwinger/Feynman parameter *)

(* Pinch surface parametrization. *)
ls = Global`ls; (* soft momentum integration variable *)
x = Global`x; (* collinear momentum fraction *)
beta = Global`\[Beta]; (* beta integration variable *)
lp = Global`lp; (* perpendicular momentum integration variable *)
eta = Global`\[Eta]; (* null vector moving opposite to external momentum *)
lambda = Global`\[Lambda]; (* scaling parameter *)

(* UV divergent surface parametrization. *)
Q = Global`Q; (* fixed loop momentum *)

(* 4D surface parametrization. *)
kPerp; (* momentum orthogonal to the external ones for 4-point kinematics *)

(* Numerator parametrization. *)
c; (* monomial coefficients, internal parameter *)


(* ::Subsection:: *)
(*Compatibility with Mathematica 12*)
If[$VersionNumber < 13.0,
  Adjugate[m_] := Det[m] * Inverse[m] // Cancel;
];


(* ::Subsection:: *)
(*Helper functions*)


(* Solutions to systems of equations we encounter may leave some variables
unconstrained. This is a normal situation, and we don't want to be warned about
it. *)
quietSolve[args___] := Quiet[Solve[args], Solve::svars];


(* Solve a linear system eqs == 0 either with the built-in Mathematica solver,
or with FiniteFlow. Return Null if there is no solution. *)
linearSolve[eqs_, vars_] := Module[
  {equations, result},

  (* Some equations may simplify to True or False. *)
  equations = Thread[eqs == 0] // DeleteCases[True];
  If[MemberQ[equations, False], Return[Null]];

  If[$UseFiniteFlow,
     Needs["FiniteFlow`"];
     (* FiniteFlow expects the coefficients to be combined over a common
     denominator, so that e.g. Numerator[...] works as expected. *)
     result = FiniteFlow`FFDenseSolve[
       equations, vars, "ApplyFunction" -> Together];
     If[result === FiniteFlow`FFImpossible, Null, result],
     (* else *)
     result = quietSolve[equations, vars];
     If[result === {}, Null, First[result]]
  ]
];


(* Get a flat list of nonzero coefficients of one or several polynomials. *)
nonzeroCoefficients[poly_, var_] :=
  If[Length[var] == 0,
     (* Return the polynomials themselves, if no variables were provided. *)
     Flatten[{poly}],
     (* Wrap poly in a list to make sure m_0 is a SparseArray as the rest of m_i
     (see documentation of CoefficientArrays for details). *)
     CoefficientArrays[{poly}, var]["NonzeroValues"] // Through // Flatten
  ];


(* Get a spanning set of vectors given as linear combinations of variables. *)
spanningSet[vectors_List, variables_List] := Module[
  {coefs, spanCoefs},

  coefs = CoefficientArrays[vectors, variables] // Last // Normal;
  spanCoefs = RowReduce[coefs] // DeleteCases[{0 ..}];
  spanCoefs . variables
];


(* ::Subsection:: *)
(*Minkowski product*)


momentumQ[p_] :=
  externalMomentumQ[p] || loopMomentumQ[p] || parameterMomentumQ[p];


(* External momenta are k[1], k[2], etc. *)
externalMomentumQ[p_] := Head[p] === k;


(* Loop momenta are l[1], l[2], etc. *)
loopMomentumQ[p_] := Head[p] === l;


(* Parameter momenta are ls[i], lp[i], eta[i], Q[i], and kPerp. *)
parameterMomentumQ[p_] := (p === kPerp) || MemberQ[{ls, lp, eta, Q}, Head[p]];


MP::usage = "MP[p,q] represents the Minkowski product of p and q.";
SetAttributes[MP, Orderless];
MP[p1_Plus, p2_] := MP[#, p2]& /@ p1;
MP[Times[c__, p1_?momentumQ], p2_] := Times[c, MP[p1, p2]];
MP[0, _] = 0;
Derivative[1, 0][MP][p1_, p2_] := p2;
Derivative[0, 1][MP][p1_, p2_] := p1;


MP2::usage = "MP2[p] represents the Minkowski product of p with itself.";
MP2[p_] := MP[p, p];


(* ::Subsection:: *)
(*Feynman integrals*)


integralVariables[data_] := Module[
  {ls, ks},

  ls = Array[l, data["LoopCount"]];
  ks = Array[k, data["LegCount"] - 1];
  Outer[MP, ls, Join[ks, ls]] // Flatten // DeleteDuplicates
];


mandelstamBasis[n_Integer] := Module[
  {maxShift},

  If[n <= 3, Return[{}]];
  maxShift = Floor[n/2] - 1;
  Join[
    Flatten @ Table[
      s[i, Mod[i + shift, n, 1]], {i, 1, n}, {shift, 1, maxShift - 1}],
    Table[s[i, Mod[i + maxShift, n, 1]], {i, 1, If[EvenQ[n], n/2, n]}]]
];


integralParametersNew[data_] := Module[
  {n},

  n = data["LegCount"];
  Join[
    (* mass parameters *)
    Union[Last /@ data["Lines"], data["SquaredLegMasses"]] // DeleteCases[0],
    (* independent Mandelstam variables *)
    mandelstamBasis[n]
  ]
];


integralParametersOld[data_] := Module[
  {n},

  n = data["LegCount"];
  Join[
    (* mass parameters *)
    Union[Last /@ data["Lines"], data["SquaredLegMasses"]] // DeleteCases[0],
    (* independent Mandelstam variables s[i, j] = MP2[p[i] + p[j]],
    where 1 <= i < j <= n-1, except s[1, n-1] *)
    Table[s[i, j], {i, n-2}, {j, i+1, n-1}] // Flatten // DeleteCases[s[1, n-1]]
  ]
];


integralParameters[data_] :=
  If[$UseNewKinematicRulesAlgorithm,
     integralParametersNew[data],
     integralParametersOld[data]];


integralRulesNew[data_] := Module[
  {n, ks, m2, conditions, products, rules},

  n = data["LegCount"];
  ks = Array[k, n];
  m2 = data["SquaredLegMasses"];

  conditions = Join[
    (* on-shell *)
    (MP2 /@ ks) - m2,
    (* momentum conservation *)
    Total @ Outer[MP, ks, ks],
    (* Mandelstam invariants definition *)
    mandelstamBasis[n] /. s[i_, j_] :> s[i, j] - MP2[k[i] + k[j]]];
  products = Flatten @ Table[MP[k[i], k[j]], {i, 1, n}, {j, i, n}];
  rules = First @ Solve[conditions == 0, products];
  Append[rules, k[n] -> -Plus @@ Array[k, n-1]]
];


integralRulesOld[data_] := Module[
  {n, m2, sums},

  n = data["LegCount"];
  m2 = data["SquaredLegMasses"];
  (* sum of all independent Mandelstam variables s[i, j] *)
  sums = Plus @@ Flatten @ Table[s[i, j], {i, n-2}, {j, i+1, n-1}] - s[1, n-1];

  Join[
    (* get rid of k[n] via momentum conservation *)
    {k[n] -> -Plus @@ Array[k, n-1]},
    (* use on-shell condition for k[1], ..., k[n-1] *)
    Array[(MP2[k[#]] -> m2[[#]])&, n-1],
    (* express their pairwise products in terms of Mandelstam variables *)
    Flatten @ Table[MP[k[i], k[j]] -> (s[i, j] - m2[[i]] - m2[[j]]) / 2,
                    {i, n-2}, {j, i+1, n-1}],
    (* use on-shell condition for k[n] to get rid of one of the Mandelstam
    variables *)
    {s[1, n-1] -> m2[[n]] + (n-3) * Plus @@ m2[[;; n-1]] - sums}
  ]
];


integralRules[data_] :=
  If[$UseNewKinematicRulesAlgorithm,
     integralRulesNew[data],
     integralRulesOld[data]];


FeynmanIntegral::usage = "FeynmanIntegral[lines,squaredLegMasses,loopCount] \
represents a Feynman integral.";
FeynmanIntegral[lines_, squaredLegMasses_, loopCount_] := Module[
  {data},

  data = <|
    "Lines" -> lines,
    "SquaredLegMasses" -> squaredLegMasses,
    "LoopCount" -> loopCount,
    "LegCount" -> Length[squaredLegMasses],
    "LineCount" -> Length[lines]
  |>;
  data["Variables"] = integralVariables[data];
  data["Parameters"] = integralParameters[data];
  data["Rules"] = integralRules[data];
  FeynmanIntegral[data]
];


(* data accessor *)
FeynmanIntegral[data_Association][key_String] := data[key];


FeynmanIntegral /: Normal[FeynmanIntegral[data_Association]] := data;


ToMomentum::usage = "ToMomentum[line] returns the momentum flowing through the \
internal line.";
ToMomentum[line_] := Plus @@ First[line];


ToInvPropagator::usage = "ToInvPropagator[line] returns the inverse propagator \
(integral denominator) corresponding to the internal line.";
ToInvPropagator[line_] := MP2[ToMomentum[line]] - Last[line];


(* denominator in the mixed representation *)
denominatorMixed[integral_] := Module[
  {n, lines},

  n = integral["LineCount"];
  lines = integral["Lines"];
  Dot[ToInvPropagator /@ lines, Array[a, n]]
];


SymanzikPolynomial::usage = "SymanzikPolynomial[integral] computes the first \
and the second Symanzik polynomial of a Feynman integral.";
(* We start with the denominator in the mixed representation:
d = \sum_i a_i (q_i^2 - m_i^2),
where q_i is the line's momentum, m_i is its mass, and a_i is the corresponding
Feynman parameter. We then rewrite d as a quadratic polynomial in the loop
momenta l_j:
d = l^T M l - 2 v^T l - J,
with some M, v, and J. Then, the Symanzik polynomials are given by
U = det(M),
F = det(M) (J + v^T M^{-1} v). *)
SymanzikPolynomial[integral_] := Module[
  {d, ls, coefs, J, v, M, U, F, rules},

  d = denominatorMixed[integral];
  ls = Array[l, integral["LoopCount"]];
  (* To extract the coefficients with CoefficientArrays, we have to
  replace MP with Times. Note that this does not introduce ambiguity
  since d is quadratic in l. *)
  coefs = Normal @ CoefficientArrays[d /. MP -> Times, ls, "Symmetric" -> True];
  J = -coefs[[1]]; v = -1/2 * coefs[[2]]; M = coefs[[3]];
  U = Det[M] // Expand;
  F = Det[M] * J + v . Adjugate[M] . v // Expand;
  rules = integral["Rules"] /. MP -> Times;
  F = Expand[F /. rules] //. rules // Expand;
  {U, F}
];


SetScale::usage = "TODO";
SetScale[integral_FeynmanIntegral] :=
  ReplaceAll[First[integral["Parameters"]] -> 1];
SetScale[expr_, integral_FeynmanIntegral] := SetScale[integral][expr];


UnsetScale::usage = "TODO";
UnsetScale[expr_, integral_FeynmanIntegral] := Module[
  {scale, parameters, rules},

  scale = First[integral["Parameters"]];
  parameters = Rest[integral["Parameters"]];
  rules = Join[(# -> # / scale)& /@ parameters, {mp_MP :> mp / scale}];
  Cancel[expr /. rules]
];
UnsetScale[integral_FeynmanIntegral][expr_] := UnsetScale[expr, integral];


(* ::Subsection:: *)
(*Landau equations*)


LandauSolutionsFeynman::indefiniteF = "Second Symanzik polynomial is not \
positive semidefinite, some IR divergences may be missed.";
LandauSolutionsFeynman::usage = "LandauSolutionsFeynman[integral] yields a \
list of kinematics-independent solutions to Landau equations in the Feynman \
parameter space.";
(* IR divergences correspond to zeros of the second Symanzik polynomial. *)
LandauSolutionsFeynman[integral_] := Module[
  {F, vars, n, equations},
  
  F = SymanzikPolynomial[integral][[2]];
  vars = integral["Parameters"];
  n = integral["LineCount"];
  (* Check that F has no minus signs when s[i,j] < 0 (aka Euclidean region) *)
  If[!FreeQ[F /. s[i_, j_] -> -s[i, j], -1],
     (* TODO Solve Landau equations in this case *)
     Message[LandauSolutionsFeynman::indefiniteF]];
  equations = MonomialList[F /. Thread[vars -> 1]];
  quietSolve[equations == 0, Array[a, n]]
];


(* We extend the solutions in the Feynman parameter space by stating explicitly
which of the unconstrained Feynman parameters are zeros. As a result, remaining
Feynman parameters can be safely assumed to be non-zero in the following. *)
extendedLandauSolutionsFeynman[integral_] := Module[
  {solutions, n, extend},
  
  solutions = LandauSolutionsFeynman[integral];
  n = integral["LineCount"];
  extend[solution_] := Module[
    {constrained, unconstrained, toConstrain, extraConstraints},
    constrained = Keys[solution];
    unconstrained = Complement[Array[a, n], constrained];
    toConstrain = Subsets[unconstrained, Length[unconstrained] - 1];
    extraConstraints = Map[(# -> 0)&, toConstrain, {2}];
    Sort @ Join[solution, #]& /@ extraConstraints
  ];
  DeleteDuplicates @ Flatten[extend /@ solutions, 1]
];


LandauEquations::usage = "LandauEquations[integral] gives a list of linear and \
quadratic Landau equations.";
LandauEquations[integral_] := Module[
  {d, ls, as, linear, quadratic},
   
  d = denominatorMixed[integral] //. integral["Rules"];
  ls = Array[l, integral["LoopCount"]];
  as = Array[a, integral["LineCount"]];
  linear = D[d, #]& /@ ls;
  quadratic = MonomialList[d, as];
  {linear, quadratic}
];


(* Given a solution in the Feynman parameter space, we extend it to a solution
in the joint space of loop momenta and Feynman parameters by solving linear
Landau equations. We keep this solution if it satisfies quadratic Landau
equations. *)
extendToMomentum[solutionFeynman_, integral_] := Module[
  {equations, ls, ks, solutionsMomentum, solutionMomentum, quadratic},

  equations = LandauEquations[integral];
  ls = Array[l, integral["LoopCount"]];
  ks = Array[k, integral["LegCount"] - 1];
  solutionsMomentum = quietSolve[(equations[[1]] /. solutionFeynman) == 0, ls];
  If[Length[solutionsMomentum] != 1, Message["TODO convertToMomentum"]];
  solutionMomentum = First[solutionsMomentum] // Collect[#, ks, Together]&;
  quadratic = Together[equations[[2]] /. solutionFeynman /. solutionMomentum //.
    integral["Rules"]];
  If[MatchQ[quadratic, {0..}],
     {solutionMomentum, solutionFeynman},
     (* TODO Could it solve Landau equations with additional constraints? *)
     (* Suspicious[solutionMomentum, solutionFeynman]] *)
     Nothing]
];


LandauSolutions::usage = "LandauSolutions[integral] yields a list of \
kinematics-independent solutions to Landau equations in the joint space of \
loop momenta and Feynman parameters.";
LandauSolutions[integral_] := Module[
  {solutionsFeynman},
 
  solutionsFeynman = extendedLandauSolutionsFeynman[integral];
  extendToMomentum[#, integral]& /@ solutionsFeynman // DeleteDuplicates
];


LandauSolutionsMomentum::usage = "LandauSolutionsMomentum[integral] yields a \
list of kinematics-independent solutions to Landau equations in the loop \
momentum space.";
LandauSolutionsMomentum[integral_] := First /@
  If[$UseNewLandauEquationsSolver,
     landauSolutionsNew[integral],
     LandauSolutions[integral]
  ];


(* ::Subsection:: *)
(*Landau equations: new solver using reduced diagrams*)


(* Compute Symanzik polynomials of a reduced diagram G/g using their
factorization properties. See, e.g., Mizera:2021icv. *)
reduceSymanzikPolynomial[UF_, contractedLines_] := Module[
  {rescaling, eps, UFeps, order, UF0, prefactor},
 
  rescaling = (a[#] -> eps)& /@ contractedLines;
  UFeps = UF /. rescaling;
  order = Exponent[First[UFeps], eps, Min];
  UF0 = Coefficient[UFeps, eps, order];
  prefactor = First[FactorTermsList[First[UF0]]];
  {Expand[UF0 / prefactor], order}
];


ReducedDiagram::usage = "TODO";
ReducedDiagram[integral_FeynmanIntegral, contractedLines_List] := Module[
  {UF, lines, reducedUF, order, data},

  lines = Sort[contractedLines];
  UF = SymanzikPolynomial[integral];
  {reducedUF, order} = reduceSymanzikPolynomial[UF, lines];
  data = <|
    "ContractedLines" -> lines,
    "SymanzikPolynomial" -> reducedUF,
    "LoopCount" -> integral["LoopCount"] - order,
    "Rules" -> ((a[#] -> 0)& /@ lines)
  |>;
  ReducedDiagram[data]
];


(* data accessor *)
ReducedDiagram[data_Association][key_String] := data[key];


ReducedDiagram /: Normal[ReducedDiagram[data_Association]] := data;


(* Find "immediate" subdiagrams of a given reduced diagram by solving the
equation U = 0. *)
subdiagrams[diagram_ReducedDiagram, integral_FeynmanIntegral] := Module[
  {as, newLines, allLines},

  as = Array[a, integral["LineCount"]];
  newLines = quietSolve[
    MonomialList @ First[diagram["SymanzikPolynomial"]] == 0, as] /.
    {(a[n_] -> 0) :> n};
  allLines = (Sort @ Join[diagram["ContractedLines"], #])& /@ newLines;
  (* At least one line should remain uncontracted. *)
  allLines = Select[allLines, (Length[#] < integral["LineCount"])&];
  ReducedDiagram[integral, #]& /@ allLines
];


(* Recursively find all subdiagrams of a given set of diagrams. *)
recursiveSubdiagrams[diagrams_, integral_FeynmanIntegral] := Module[
  {new},

  (* recursion stopping condition *)
  If[diagrams === {}, Return[{}]];
  new = Complement[Flatten[subdiagrams[#, integral]& /@ diagrams], diagrams];
  DeleteDuplicates @ Join[diagrams, new, recursiveSubdiagrams[new, integral]]
];


(* Find all reduced diagrams of an integral by recursively solving the equation
U = 0 for reduced diagrams starting with the trivial reduced diagram
corresponding to the original integral. *)
ReducedDiagrams[integral_FeynmanIntegral] := 
  recursiveSubdiagrams[{ReducedDiagram[integral, {}]}, integral];


(* Solve Landau equations for a reduced diagram in the parameter space. *)
landauSolutionsAlpha[diagram_ReducedDiagram, integral_FeynmanIntegral] := Module[
  {U, F, solutions},

  {U, F} = diagram["SymanzikPolynomial"];
  If[!FreeQ[F /. s[i_, j_] -> -s[i, j], -1],
     Message[LandauSolutionsFeynman::indefiniteF]];
  solutions = quietSolve[MonomialList[F] == 0, Array[a, integral["LineCount"]]];
  (* Keep only solutions with U != 0. *)
  solutions = Select[solutions, ((U /. #) =!= 0)&];
  (Sort @ Join[diagram["Rules"], #])& /@ solutions
];


(* Solve Landau equations in the parameter space for each reduced diagram. *)
landauSolutionsAlpha[integral_FeynmanIntegral] := Module[
  {diagrams},

  diagrams = ReducedDiagrams[integral];
  DeleteDuplicates @ Flatten[landauSolutionsAlpha[#, integral]& /@ diagrams, 1]
];


landauSolutionsNew[integral_FeynmanIntegral] :=
  extendToMomentum[#, integral]& /@ landauSolutionsAlpha[integral];


(* ::Subsection:: *)
(*Soft-collinear parametrization of solutions to Landau equations*)


(* If the given momentum expressed in terms of external momenta {k[1], ...,
k[n-1]} is collinear to one of them or k[n], return this external momentum,
otherwise return Null. *)
collinearExternalMomentum[momentum_, n_] := Module[
  {coefficients, nonzero},
 
  coefficients = Coefficient[momentum, Array[k, n-1], 1];
  nonzero = Position[coefficients, Except[0], {1}, Heads -> False];
  If[Length[nonzero] == 1,
     k[nonzero[[1, 1]]],
     (* Special case: proportionality to k[n] means that all coefficients of
     k[1], ..., k[n-1] are the same. *)
     If[SameQ @@ coefficients, k[n]]]
];


(* For a given solution of the Landau equations, check whether a line is soft,
hard or collinear to one of the external momenta. *)
getLineType[solution_, integral_][line_] := Module[
  {momentum, invPropagator, collinearMomentum},

  momentum = ToMomentum[line] /. solution /. integral["Rules"] // Together;
  If[momentum === 0, Return[Soft]];
  invPropagator =
    ToInvPropagator[line] /. solution //. integral["Rules"] // Together;
  If[invPropagator =!= 0, Return[Hard]];
  collinearMomentum = collinearExternalMomentum[momentum, integral["LegCount"]];
  If[collinearMomentum =!= Null, Return[Collinear[collinearMomentum]]];
  Message[PinchSurfacesLineTypes::unknown];
  Unknown
];


(* Return a list of line types (soft, collinear, hard) for a given solution of
the Landau equations. *)
getLineTypes[integral_][solution_] :=
  getLineType[solution, integral] /@ integral["Lines"];


PinchSurfacesLineTypes::unknown = "One of the inverse propagators vanishes \
although the corresponding momentum is neither soft nor collinear to one of \
the external momenta.";
PinchSurfacesLineTypes::usage = "TODO";
(* NB: at this point, we have not yet checked the degree of divergence, so some
of these surfaces may not lead to an actual divergence. *)
PinchSurfacesLineTypes[integral_] := Module[
  {solutions},

  solutions = LandauSolutionsMomentum[integral];
  getLineTypes[integral] /@ solutions // DeleteDuplicates
];


(* ::Subsection:: *)
(*Pinch surfaces*)


(* ::Subsubsection:: *)
(*Parametrization in the neighborhood of a surface*)


(* Return soft momentum conditions for a given pinch surface described by its
line types (soft, collinear, hard). *)
getSoftMomenta[lineTypes_, integral_] := Module[
  {softLines, softMomenta, solutions, lhs, rhs},

  softLines = Pick[integral["Lines"], MatchQ[Soft] /@ lineTypes];
  softMomenta = ToMomentum /@ softLines /. integral["Rules"];
  solutions = quietSolve[softMomenta == 0, Array[l, integral["LoopCount"]]];
  If[Length[solutions] != 1, Message["TODO"]];
  (* Add an O(lambda^2) perturbation to the soft momenta. *)
  {lhs, rhs} = First[solutions] // {Keys, Values} // Through;
  Thread[lhs -> rhs + lambda^2 * Array[ls, Length[rhs]]]
];


(* Update current state with a new collinear momentum. *)
SetAttributes[updateState, HoldFirst];
updateState[state_, new_] := (
  ++state["counter"];
  AppendTo[state["collinear"], new];
  state["all"] = Append[state["all"] /. new, new];
);


(* Add a new collinear momentum to the current state in order to match current
line types (soft, collinear, hard) to target ones. *)
SetAttributes[addCollinearMomentum, HoldFirst];
addCollinearMomentum[
  state_, currentLineTypes_, targetLineTypes_, integral_
] := Module[
  {mismatch, lineMomentum, i, j, solutions, new},

  (* index of the first line that doesn't match its target type *)
  mismatch = First@FirstPosition[
    MapThread[UnsameQ, {targetLineTypes, currentLineTypes}], True];
  If[(Head[targetLineTypes[[mismatch]]] =!= Collinear)
     || (currentLineTypes[[mismatch]] =!= Hard),
     (* TODO: add tag *)
     Throw[$Failed]];

  lineMomentum = ToMomentum[integral["Lines"][[mismatch]]] /.
    integral["Rules"] /. state["all"];
  (* index of the external momentum *)
  i = Last @ First[targetLineTypes[[mismatch]]];
  j = state["counter"];

  solutions = quietSolve[
    lineMomentum == x[j]*k[i] + lambda^2*beta[j]*eta[i] + lambda*lp[i, j],
    Array[l, integral["LoopCount"]]];
  If[Dimensions[solutions] =!= {1, 1}, Message["TODO"]];
  new = solutions[[1, 1]];
  updateState[state, new];
];


(* In the neighborhood of a pinch surface, we parametrize soft momenta as
q[j] = lambda^2 ls[j],
where "s" stands for "soft", and momenta collinear to k[i] as
q[j] = x[j] k[i] + lambda^2 beta[j] eta[i] + lambda lp[i, j],
where "p" stands for "perpendicular", see eqs. (2.1) and (2.2) of
arXiv:1812.03753 for details. *)
(* TODO: This code should be rewritten in functional style, without states. *)
parametrizePinch[lineTypes_, integral_] := Module[
  {softMomenta, state, currentLineTypes},
 
  softMomenta = getSoftMomenta[lineTypes, integral];

  (* get collinear part iteratively *)
  state = <|"all" -> softMomenta, "collinear" -> {}, "counter" -> 1|>;
  While[True,
    currentLineTypes = getLineTypes[integral][state["all"] /. lambda -> 0];
    If[currentLineTypes === lineTypes, Break[]];
    addCollinearMomentum[state, currentLineTypes, lineTypes, integral];
  ];
  <|"Parametrization" -> state["all"],
    "SoftPart" -> softMomenta, 
    "CollinearPart" -> state["collinear"]|>
];


(* ::Subsubsection:: *)
(*Scaling and degree of divergence*)


LibbyStermanScaling::usage = "TODO";
LibbyStermanScaling[polynomial_, surface_, integral_] := Module[
  {restriction, leadingTerm},
 
  (* TODO: rewrite without series. *)
  restriction = polynomial /. surface["Parametrization"] //.
    integral["Rules"] /. PinchSurfaceRules[integral];
  leadingTerm = Series[restriction, lambda -> 0];
  If[Head[leadingTerm] === SeriesData,
     (* See documentation of SeriesData. *)
     leadingTerm[[4]] / leadingTerm[[6]],
     (* Else, expression is independent of lambda. *)
     0
  ]
];


(* operator form *)
LibbyStermanScaling[surface_, integral_][polynomial_] :=
  LibbyStermanScaling[polynomial, surface, integral];


degreeOfDivergence[data_, integral_] := Module[
  {invPropagators, scalings, expectedScalings},

  invPropagators = ToInvPropagator /@ integral["Lines"];
  scalings = LibbyStermanScaling[data, integral] /@ invPropagators;
  expectedScalings = data["LineTypes"] /.
    {Soft -> 4, Collinear[_] -> 2, Hard -> 0};
  If[scalings =!= expectedScalings, Message["TODO"]];
  8 * data["SoftConditionCount"] + 4 * data["CollinearConditionCount"] -
    Total[scalings]
];


(* ::Subsubsection:: *)
(*Pinch surface definition*)


PinchSurface::usage = "TODO";
PinchSurface[lineTypes_, integral_] := Module[
  {data},
 
  data = parametrizePinch[lineTypes, integral];
  data["LineTypes"] = lineTypes;
  data["SoftLineCount"] = Count[lineTypes, Soft];
  data["CollinearLineCount"] = Count[lineTypes, Collinear[_]];
  data["SoftConditionCount"] = Length[data["SoftPart"]];
  data["CollinearConditionCount"] = Length[data["CollinearPart"]];
  data["Dimension"] = 4 * integral["LoopCount"] -
    4 * data["SoftConditionCount"] - 3 * data["CollinearConditionCount"];
  data["DegreeOfDivergence"] = degreeOfDivergence[data, integral];
   
  PinchSurface[data]
];


(* data accessor *)
PinchSurface[data_Association][key_String] := data[key];


PinchSurface /: Normal[PinchSurface[data_Association]] := data;


(* Conditions on parameter momenta *)
PinchSurfaceRules::usage = "TODO";
PinchSurfaceRules[integral_] := Module[
  {n},

  n = integral["LegCount"];
  {MP2[eta[i_]] -> 0,
   MP[eta[i_], lp[i_, j_]] -> 0, 
   MP[k[i_], lp[i_, j_]] -> 0,
   (* i = n is a special case as we eliminate k[n]. *)
   MP[k[n-1], lp[n, j_]] -> -Sum[MP[k[i], lp[n, j]], {i, n-2}]}
];


PinchSurfaces::usage = "TODO";
PinchSurfaces[integral_] := 
  PinchSurface[#, integral]& /@ PinchSurfacesLineTypes[integral];


DivergentPinchSurfaces::usage = "TODO";
DivergentPinchSurfaces[integral_] :=
  Select[PinchSurfaces[integral], (#["DegreeOfDivergence"] <= 0)&];


(* ::Subsubsection:: *)
(*Basis of IR finite numerators*)


(* Check if a given monomial satisfies a UV scaling bound, or a list thereof. *)
boundedQ[momenta_List -> bound_Integer][monomial_] :=
  Exponent[monomial /. Thread[momenta -> lambda*momenta], lambda] <= bound;
boundedQ[bounds_List][monomial_] := And @@ (boundedQ[#][monomial]& /@ bounds);


(* A basis of all possible numerators of a given degree in loop momenta. *)
generalNumerators[integral_, degree_] := Module[
  {ls, ks, quadratic, linear, variables, weights, exponents},

  ls = Array[l, integral["LoopCount"]];
  ks = Array[k, integral["LegCount"] - 1];
  quadratic = Outer[MP, ls, ls] // Flatten // DeleteDuplicates;
  linear = Outer[MP, ls, ks] // Flatten // Append[s[1, 2]];
  variables = Join[quadratic, linear];
  weights = Join[ConstantArray[2, Length[quadratic]],
                 ConstantArray[1, Length[linear]]];
  (* Find all possible choices of variable exponents. A conceptually cleaner way
  would be to call FrobeniusSolve multiple times with the second argument being
  0, 1, ..., degree, and excluding s[1,2] as it does not scale. What we actually
  do is we assign an "incorrect" weight 1 to s[1, 2] (instead of 0). This trick
  simplifies the code as we now need to call FrobeniusSolve only once. *)
  exponents = FrobeniusSolve[weights, degree];
  (* Exponent of s[1, 2] is wrong because of the trick we used, so it needs to
  be fixed. *)
  exponents[[All, -1]] = degree - Total[exponents[[All, ;; -2]], {2}];
  Inner[Power, variables, #, Times]& /@ exponents // Sort];


(* Same but also apply UV scaling bounds on the loop momenta. *)
generalNumerators[integral_, degree_, bounds_] :=
  Select[generalNumerators[integral, degree], boundedQ[bounds]];


(* Divergent part of a numerator on a given pinch surface. *)
divergentPart[numerator_, surface_, integral_] := Module[
  {restricted},
   
  restricted = numerator /. surface["Parametrization"] //. integral["Rules"] /.
    PinchSurfaceRules[integral] // SetScale[integral];
  (* Take non-zero coefficients up to lambda^{-degree of divergence} *)
  Coefficient[restricted, lambda, Range[0, -surface["DegreeOfDivergence"]]] //
    DeleteCases[0]
];


(* A list of conditions on the numerator coefficients which ensure its
convergence on a pinch surface. *)
convergenceConditions[numerator_, surface_, integral_] := Module[
  {divergent, notVars, vars},
   
  divergent = divergentPart[numerator, surface, integral];
  notVars = Alternatives[_c, Sequence @@ integral["Parameters"]];
  vars = Cases[Variables[divergent], Except[notVars]];
  nonzeroCoefficients[divergent, vars]
];


IRFiniteNumerators::usage = "IRFiniteNumerators[integral, degree, bounds] \
computes a basis of homogeneous IR finite numerators of a given degree with an \
optional list of UV bounds for a Feynman integral.";
IRFiniteNumerators[integral_, degree_, bounds_: {}] := Module[
  {monomials, coefficients, numerator, surfaces, equations, solution},
  
  monomials = generalNumerators[integral, degree, bounds] // SetScale[integral];
  coefficients = Array[c, Length[monomials]];
  numerator = coefficients . monomials;
  surfaces = DivergentPinchSurfaces[integral];
  equations = 
    convergenceConditions[numerator, #, integral]& /@ surfaces // Flatten;
  solution = linearSolve[equations, coefficients];
  If[solution === Null,
     {},
     nonzeroCoefficients[numerator /. solution, coefficients] //
       UnsetScale[integral]
  ]
];


(* ::Subsection:: *)
(*UV divergences*)


(* Maximal rank consistent with superficial UV finiteness. *)
maxUVRank[integral_] := 2*integral["LineCount"] - 4*integral["LoopCount"] - 1;


(* ::Subsubsection:: *)
(*UV divergent surface definition*)


uvParametrize[diagram_ReducedDiagram, integral_FeynmanIntegral] := Module[
  {ls, fixedIds, allFixedMomenta, fixedMomenta, constants, fixCondition,
   freeMomenta, scaling},

  ls = Array[l, integral["LoopCount"]];
  fixedIds =
    Complement[Range[integral["LineCount"]], diagram["ContractedLines"]];
  allFixedMomenta = (ToMomentum /@ integral["Lines"][[fixedIds]]) /. k[_] -> 0;
  fixedMomenta = spanningSet[allFixedMomenta, ls];
  constants = Array[Q, Length[fixedMomenta]];
  fixCondition = First @ quietSolve[fixedMomenta == constants, ls];
  freeMomenta = Complement[ls, fixCondition[[All, 1]]];
  scaling = Thread[freeMomenta -> lambda * freeMomenta];
  Join[scaling, fixCondition /. scaling] // Sort
];


UVDivergentSurface::usage = "TODO";
UVDivergentSurface[diagram_ReducedDiagram, integral_FeynmanIntegral] := Module[
  {data},

  data = <|
    "Parametrization" -> uvParametrize[diagram, integral],
    "LoopCount" -> integral["LoopCount"] - diagram["LoopCount"],
    "ScaledLineCount" -> Length[diagram["ContractedLines"]]
  |>;
  data["FixedLineCount"] = integral["LineCount"] - data["ScaledLineCount"];
  data["Dimension"] = 4 * data["LoopCount"];
  data["DegreeOfDivergence"] = 4*data["LoopCount"] - 2*data["ScaledLineCount"];

  UVDivergentSurface[data]
];


(* data accessor *)
UVDivergentSurface[data_Association][key_String] := data[key];


UVDivergentSurface /: Normal[UVDivergentSurface[data_Association]] := data;


UVDivergentSurfaces::usage = "TODO";
UVDivergentSurfaces[integral_FeynmanIntegral] := Module[
  {all, proper},

  (* Exclude the original diagram from the list of reduced diagrams. *)
  all = ReducedDiagrams[integral];
  proper = Select[all, (Length[#["ContractedLines"]] > 0)&];
  UVDivergentSurface[#, integral]& /@ proper
];


(* ::Subsubsection:: *)
(*UV-finite subspace*)


(* TODO Common with IR, move to the beginning! *)
(* Impose relations on the ansatz coefficients and return a basis in the
resulting subspace. *)
restrict[ansatz_, coefficients_List, relations_List] := Module[
  {solution},

  solution = linearSolve[relations, coefficients];
  If[solution === Null, {},
     nonzeroCoefficients[ansatz /. solution, coefficients]]
];


(* Find conditions on the ansatz coefficients which ensure convergence on a UV
divergent surface. *)
uvFiniteConditions[
  ansatz_, surface_UVDivergentSurface, integral_FeynmanIntegral
] := Module[
  {parametrized, exponent, divergent, variables},

  parametrized = ansatz /. surface["Parametrization"];
  exponent = Exponent[parametrized, lambda];
  (* Take non-zero coefficients of order lambda^{-degree of divergence} and
  higher. *)
  divergent = Coefficient[
    parametrized, lambda, Range[-surface["DegreeOfDivergence"], exponent]] // 
    DeleteCases[0];
  (* The divergent part should vanish for any choice of variables; variables in
  this case are dot products (of loop momenta and parameter momenta). *)
  variables = Cases[Variables[divergent], _MP];
  nonzeroCoefficients[divergent, variables]
];


UVFiniteSubspace::usage = "TODO";
UVFiniteSubspace[space_List, integral_FeynmanIntegral] := Module[
  {c, coefficients, ansatz, surfaces, equations},

  coefficients = Array[c, Length[space]];
  ansatz = coefficients . space;
  surfaces = UVDivergentSurfaces[integral];
  equations = uvFiniteConditions[ansatz, #, integral]& /@ surfaces // Flatten;
  restrict[ansatz, coefficients, equations]
];
(* special case: empty space *)
UVFiniteSubspace[{}, _FeynmanIntegral] = {};


(* operator form *)
UVFiniteSubspace[integral_FeynmanIntegral][space_List] :=
  UVFiniteSubspace[space, integral];


(* ::Subsection:: *)
(*IR divergences*)


(* ::Subsubsection:: *)
(*IR-finite subspace*)


(* Find conditions on the ansatz coefficients which ensure convergence on an IR
divergent surface. *)
irFiniteConditions[
  ansatz_, surface_PinchSurface, integral_FeynmanIntegral
] := Module[
  {parametrized, divergent, notVariables, variables},

  parametrized = ansatz /. surface["Parametrization"] //. integral["Rules"] /.
    PinchSurfaceRules[integral] // SetScale[integral];
  (* Take non-zero coefficients up to order lambda^{-degree of divergence}. *)
  divergent = Coefficient[
    parametrized, lambda, Range[0, -surface["DegreeOfDivergence"]]] // 
    DeleteCases[0];
  (* The divergent part should vanish for any choice of variables (everything is
  a variable except the ansatz coefficients and the kinematic parameters). *)
  notVariables = Alternatives[_c, Sequence @@ integral["Parameters"]];
  variables = Cases[Variables[divergent], Except[notVariables]];
  nonzeroCoefficients[divergent, variables]
];


IRFiniteSubspace::usage = "TODO";
IRFiniteSubspace[space_List, integral_FeynmanIntegral, surfaces_List] := Module[
  {coefficients, ansatz, equations},

  coefficients = Array[c, Length[space]];
  ansatz = coefficients . space // SetScale[integral];
  equations = irFiniteConditions[ansatz, #, integral]& /@ surfaces // Flatten;
  restrict[ansatz, coefficients, equations] // UnsetScale[integral]
];
(* special case: empty space *)
IRFiniteSubspace[{}, _FeynmanIntegral] = {};


IRFiniteSubspace[space_List, integral_FeynmanIntegral] :=
  IRFiniteSubspace[space, integral, DivergentPinchSurfaces[integral]];


(* operator forms *)
IRFiniteSubspace[integral_FeynmanIntegral, surfaces_List][space_List] :=
  IRFiniteSubspace[space, integral, surfaces];
IRFiniteSubspace[integral_FeynmanIntegral][space_List] :=
  IRFiniteSubspace[space, integral];


(* ::Subsection:: *)
(*Evanescent numerators*)


evanescentConditions[num_, integral_FeynmanIntegral] := Module[
  {fourPoint, basis, coefficients, c, rules, restriction},

  fourPoint = (integral["LegCount"] == 4);
  basis = If[fourPoint, Join[Array[k, 3], {kPerp}], Array[k, 4]];
  coefficients = Array[c, {integral["LoopCount"], 4}];
  rules = Thread[Array[l, integral["LoopCount"]] -> coefficients . basis];
  If[fourPoint, rules = Join[rules, {MP[k[_], kPerp] -> 0, MP2[kPerp] -> 1}]];
  restriction = num //. rules //. integral["Rules"] // SetScale[integral];
  nonzeroCoefficients[restriction, Flatten[coefficients]]];


EvanescentSubspace::usage = "TODO";
EvanescentSubspace[space_List, integral_FeynmanIntegral] := Module[
  {coefficients, ansatz, rules4d, equations},

  coefficients = Array[c, Length[space]];
  ansatz = coefficients . space // SetScale[integral];
  equations = evanescentConditions[ansatz, integral];
  restrict[ansatz, coefficients, equations] // UnsetScale[integral]
];
(* special case: empty space *)
EvanescentSubspace[{}, _FeynmanIntegral] = {};


(* operator form *)
EvanescentSubspace[integral_FeynmanIntegral][space_List] :=
  EvanescentSubspace[space, integral];


(* ::Subsection:: *)
(*Numerator bases*)


UpToRank::usage = "UpToRank[rank, integral] computes a basis of all possible \
integral numerators up to a given rank.";
UpToRank[rank_Integer, integral_FeynmanIntegral] := Module[
  {ls, ks, quadratic, linear, variables, weights, exponents},

  If[rank < 0, Return[{}]];
  (* TODO Use integral["Variables"] directly. *)
  ls = Array[l, integral["LoopCount"]];
  ks = Array[k, integral["LegCount"] - 1];
  quadratic = Outer[MP, ls, ls] // Flatten // DeleteDuplicates;
  linear = Outer[MP, ls, ks] // Flatten // Append[s[1, 2]];
  variables = Join[quadratic, linear];
  weights = Join[ConstantArray[2, Length[quadratic]],
                 ConstantArray[1, Length[linear]]];
  (* Find all possible choices of variable exponents. A conceptually cleaner way
  would be to call FrobeniusSolve multiple times with the second argument being
  0, 1, ..., rank, and excluding s[1, 2] as it does not scale. What we actually
  do is we assign an "incorrect" weight 1 to s[1, 2] (instead of 0). This trick
  simplifies the code as we now need to call FrobeniusSolve only once. *)
  exponents = FrobeniusSolve[weights, rank];
  (* Exponent of s[1, 2] is wrong because of the trick we used, so it needs to
  be fixed. *)
  exponents[[All, -1]] = rank - Total[exponents[[All, ;; -2]], {2}];
  Inner[Power, variables, #, Times]& /@ exponents // Sort];


(* ::Section:: *)
(*End package*)


End[]; (* "`Private`" *)


EndPackage[];
