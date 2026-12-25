# Peeling off the center in Lean 4

This repository contains a Lean 4 proof of the peeling-off conjecture for
braided fusion categories over ℂ. The conjecture is stated in
[*Note on proliferation transitions of non-Abelian anyons*](https://arxiv.org/abs/2608.20604),  and proved by Eric Rowell.

The Lean formalization was developed by ChatGPT 6.3 Astra.
It follows a variant of Eric Rowell’s proof, uses a centralizer argument,
and builds on the Canon library in
[Quantum topology in Lean](https://github.com/formal-math-library/quantum-topology).

## The theorem

Let $j \colon \mathcal B \hookrightarrow \mathcal C$ be a fully faithful
linear braided tensor functor between braided fusion categories. Assume
$\mathcal C$ is nondegenerate. The category $\mathcal B$ may be degenerate.
Write $\iota^-$ for the negative embedding of $\mathcal B^{\mathrm{rev}}$
into the Drinfeld center $\mathcal Z(\mathcal B)$. The diagonal algebra has
underlying object

$$
A^\natural =
  \bigoplus_{b \in \mathrm{Irr}(\mathcal B)}
  \iota^-(b^\vee) \boxtimes j(b).
$$

Condensing this algebra recovers $\mathcal C$. More precisely, the category
of local modules is braided tensor equivalent to $\mathcal C$.

$$
  (\mathcal Z(\mathcal B) \boxtimes \mathcal C)^0_{A^\natural}
  \simeq_{\mathrm{br}} \mathcal C.
$$

[Statement.lean](PeelingOff/Statement.lean) defines the proposition.
[Theorem.lean](PeelingOff/Theorem.lean) proves two versions.

- `PeelingOff.peelingOff_box j hC` uses Canon's constructed Deligne
  product and the duals supplied by fusion. Here `hC : HasTrivialMugerCenter C`.
- `PeelingOff.peelingOff j T` proves `PeelingOffStatement j T` for any
  chosen braided fusion realization T of the final product. Apply it to
  hC to obtain the braided equivalence.

Both versions use a common hom universe for B and C. The proof constructs
the intermediate product and the Schauenburg functor, then uses full
faithfulness to identify the centralizer. The separate theorem
[Schauenburg.equivalence](PeelingOff/SchauenburgEquivalence.lean) upgrades
that functor to an equivalence by comparing dimensions.

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and Git. From the root
of a clone, run

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The first command fetches the Mathlib build cache. Allow extra time and
disk space on the first run for the Lean toolchain and Canon checkout.
[lean-toolchain](lean-toolchain) selects Lean 4.33.1 and
[lake-manifest.json](lake-manifest.json) pins the dependencies, including
[Canon at `4934c65`](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library).
On case-insensitive volumes, the upstream directories `Kontsevich/PushOff`
and `Kontsevich/Pushoff` collide. Lake may report local changes to Canon.
Neither directory is imported here.

[Check.lean](Check.lean) prints the signatures and audits the transitive
axioms of 70 declarations. Any axiom outside `propext`, `Classical.choice`
and `Quot.sound` makes the command fail. This includes `sorryAx`, Lean's
placeholder for incomplete proofs. The [GitHub Actions workflow](.github/workflows/verify.yml)
builds the library and runs the same checks on pushes and pull requests.

To inspect just the main result in a Lean file, use

```lean
import PeelingOff

#print PeelingOff.PeelingOffStatement
#check PeelingOff.peelingOff
#check PeelingOff.peelingOff_box
#print axioms PeelingOff.peelingOff
```

## Citation and license

Use [CITATION.cff](CITATION.cff) for the formalization and record the commit
you checked with `git rev-parse HEAD`. For the original statement of the
conjecture, cite the paper linked above.

This repository is licensed under the [Apache License 2.0](LICENSE).
[NOTICE](NOTICE) credits the Canon code adapted for the Schauenburg comparison.

## Proof guide

Canon places the dual in the first factor. We write S and T for the
product functors into P and Q respectively.

| Object | Canon formulation |
| --- | --- |
| P | B with reversed braiding ⊠ C |
| Q | Z(B) ⊠ C |
| A in P | `canonicalAlgebra (𝟭 B) j S` |
| Aⁿᵃᵗ in Q | `canonicalAlgebra (negative B) j T` |
| X | `LocalMod (canonicalAlgebra (negative B) j T)` |
| E on objects | `rightInduction_obj j S Y` identifies E(Y) with the free right module on S(1,Y) |

Canon writes a half-braiding as Z ⊗ U → U ⊗ Z. Its positive and negative
embeddings have crossings c(Z,U) and c(U,Z)⁻¹ respectively.
The functor `negative B` moves the reversal to the target so that Canon's
next reversal restores the braiding on Z(B).

The two module tensor products matter for absorption. `ProjMod A` uses
the inverse crossing c(M,A)⁻¹. `RightMod A` uses c(A,M),
which goes with the positive lift of A in Canon's center convention.
The project proves absorption for both. The change of completion in
[RightAbsorption.lean](PeelingOff/RightAbsorption.lean) transfers the underlying equivalence. The tensorator
comes from free induction with the reversed braiding. On local modules the
two induced left actions agree by locality.

### 1 — absorption and reduction

- [DiagonalAlgebra.lean](PeelingOff/DiagonalAlgebra.lean) proves `absorption_condensable` and
  `diagonal_condensable` using Canon's canonical algebra theorem.
- [Absorption.lean](PeelingOff/Absorption.lean) proves full faithfulness of the specified induction
  functor using Canon's Hom calculation. The identity
  FPdim(ProjMod A) · FPdim(B) = FPdim(B) · FPdim(C) gives essential
  surjectivity by `essSurj_of_FPdimCat_le`.
- [RightAbsorption.lean](PeelingOff/RightAbsorption.lean) provides `rightAbsorptionEquivalence`,
  `rightAbsorption_tensor` and `rightAbsorption_isMonoidal` for transporting
  the specified E and its inverse through the center.
- [Dimension.lean](PeelingOff/Dimension.lean) proves nondegeneracy of Q, fusion of X, and
  FPdim(X) = FPdim(C). It cancels FPdim(B)² in
  FPdim(X) · FPdim(Aⁿᵃᵗ)² = FPdim(Q) = FPdim(B)² · FPdim(C).
- [Reduction.lean](PeelingOff/Reduction.lean) proves that centralizing the negative copy forces
  the positive half-braiding. Hence forgetting the half-braiding on this
  image is full and braided. Equal dimensions then give the equivalence.
- [Statement.lean](PeelingOff/Statement.lean) and [Goal.lean](PeelingOff/Goal.lean) separate the target proposition from
  the central embedding criterion. [Check.lean](Check.lean) prints the signatures and
  axiom dependencies.

### 2 — the ambient embedding

The bundled result is `PeelingOff.exists_ambient_embedding S T j hC` in
[AmbientEmbedding.lean](PeelingOff/AmbientEmbedding.lean), where `hC : HasTrivialMugerCenter C`.
To keep the same choice of functor across constructions, use
`let emb := ambientEmbedding S T hC`. The functor `emb.F : Q ⥤ DrinfeldCenter P`
is independent of j. Its full faithfulness follows from Canon's theorem
on braided functors out of nondegenerate fusion categories and the
nondegeneracy of Q proved in Milestone 1. Exactness follows from
semisimplicity. No nondegeneracy of B or P is needed.

| Result | Meaning |
| --- | --- |
| `emb.comparison` | A monoidal natural isomorphism on pairs identifying F(T(z,x)) with the center pair (z,ι⁺(x)) over S. |
| `emb.restriction` | On B with reversed braiding and C, the composite is monoidally isomorphic to the positive lift of S. |
| `emb.pairing j` | The two functors on B × B used for the diagonal algebras agree up to monoidal natural isomorphism after mapping into Z(P). |
| `emb.diagonal j` | An isomorphism F(Aⁿᵃᵗ) ≅ ι⁺(A) in Z(P) whose forward map satisfies `IsMonHom`. |
| `emb.centralizes W Y` | F(W) centralizes the negative lift of S(1,Y) for every W in Q and Y in C. |

[CenterRestriction.lean](PeelingOff/CenterRestriction.lean) computes half-braidings on the generating pairs.
[CenterExtension.lean](PeelingOff/CenterExtension.lean) uses Canon's `Generates.exists_braided_extension`
to extend the explicit functor and retain the comparison on pairs.
[AlgebraTransport.lean](PeelingOff/AlgebraTransport.lean) proves the general `canonicalAlgebra_iso` lemma.
It assembles the component isomorphisms on simple summands, extends the
formula to arbitrary dual pairs and uses monoidality to check the unit
and multiplication.

### 3 — the local embedding

Write Ã = ι⁺(A) in Z(P) and D = LocalMod(Ã). The theorem
`exists_local_embedding S T j emb hC` in [LocalEmbedding.lean](PeelingOff/LocalEmbedding.lean) gives a
fully faithful, exact, ℂ-linear braided tensor functor J from X to D.
Forgetting the module action gives exactly F applied to the underlying
object and morphism. For each Y in C, define L(Y) as the free local module
on the negative lift of S(1,Y). Every J(M) centralizes every L(Y).

The lift is available separately for other braided functors preserving
finite colimits. Given an algebra isomorphism i from F(Aⁿᵃᵗ) to Ã,
`localLift F i` uses the action

$$
F(M) \otimes \widetilde A
  \xrightarrow{1\otimes i^{-1}} F(M) \otimes F(A^\natural)
  \xrightarrow{\mu^F} F(M \otimes A^\natural)
  \xrightarrow{F(\rho_M)} F(M).
$$

| File | Checked result |
| --- | --- |
| [LocalAction.lean](PeelingOff/LocalAction.lean) | The transported action is local. Full faithfulness and linearity pass to the lift. |
| [Balance.lean](PeelingOff/Balance.lean) | Both arrows defining the relative tensor product agree with the transported arrows after identifying their domains and codomains. |
| [CoforkTransport.lean](PeelingOff/CoforkTransport.lean) | Transport preserves the coequalizer property of the relative tensor projection. |
| [LocalTensor.lean](PeelingOff/LocalTensor.lean) | Canon's universal property gives the braided tensor structure. The formulas `localLift_unit` and `localLift_tensorπ` fix the comparison maps. |
| [NegativeFree.lean](PeelingOff/NegativeFree.lean) | Centralization can be checked on free generators in arbitrary hom universes. |
| [LocalEmbedding.lean](PeelingOff/LocalEmbedding.lean) | D is fusion, and the diagonal specialization of J is exact and centralizes L. |

### 4 — the Schauenburg comparison

For a condensable algebra A in any braided fusion category P, put
Ã = ι⁺(A) and D = LocalMod(Ã) in Z(P). The functor
`PeelingOff.Schauenburg.K A` maps D to Z(RightMod A). It keeps the
underlying right module. If M has half-braiding γ in Z(P) and V is an
arbitrary right A-module, its new half-braiding is characterized by

$$
  \overline{\gamma}_V \circ \pi_{M,V}
   = \pi_{V,M} \circ \gamma_{V},
$$

where π is the projection to the relative tensor product and the
underlying objects on the right are implicit. Locality and compatibility
of the action with γ make this well-defined. Only the half-braiding of
Ã is fixed to be the ambient braiding.

| File | Checked result |
| --- | --- |
| [SchauenburgBase.lean](PeelingOff/SchauenburgBase.lean) | Forget the central structure and retain the right action. |
| [SchauenburgHalf.lean](PeelingOff/SchauenburgHalf.lean) | Descend the half-braiding and its inverse. The equation above is `tensorπ_half`. |
| [SchauenburgTensor.lean](PeelingOff/SchauenburgTensor.lean) | Identify both tensor products on representatives using preservation of coequalizers. |
| [SchauenburgMonoidal.lean](PeelingOff/SchauenburgMonoidal.lean) | The unit and tensor isomorphisms are central and K is braided. |
| [SchauenburgLinear.lean](PeelingOff/SchauenburgLinear.lean) | K and center transport are additive and ℂ-linear. |
| [ComparisonFull.lean](PeelingOff/ComparisonFull.lean), [Schauenburg.lean](PeelingOff/Schauenburg.lean) | Nondegeneracy of D implies fullness, and monoidality with nonzero unit gives faithfulness. |

The independent strengthening in [SchauenburgDimension.lean](PeelingOff/SchauenburgDimension.lean) and
[SchauenburgEquivalence.lean](PeelingOff/SchauenburgEquivalence.lean) uses

$$
  \mathrm{FPdim}(\mathcal Z(\mathcal P_A))
  = \frac{\mathrm{FPdim}(\mathcal P)^2}{\mathrm{FPdim}(A)^2}
  = \mathrm{FPdim}(\mathcal D).
$$

Thus `Schauenburg.K_isEquivalence` holds for the explicit K. The
theorem `Schauenburg.equivalence A hA` packages it as a braided tensor
equivalence. This result treats positive lifts of condensable algebras
in braided fusion categories.

### 5 — the negative copy and the conclusion

For a braided functor U from C to P, suppose free induction E along U is
a linear equivalence to RightMod A. Define G by applying K and transporting
the center along the inverse of E. On the free generators of E(X) and
E(Y), the half-braiding of the free negative module on U(X) is the image
of the inverse crossing from X ⊗ Y to Y ⊗ X, with tensorators inserted.
This computes the sign before transport.

- [FreeNegativeTransport.lean](PeelingOff/FreeNegativeTransport.lean) proves the crossing formula on induced
  modules. [NegativeTransport.lean](PeelingOff/NegativeTransport.lean) shows that testing on the image of
  an equivalence suffices to identify the central object.
- `Schauenburg.hasNegativeComparison` gives G(L(X)) ≅ ι⁻(X) for each X.
  For U = `sndFunctor S`, `absorption_comparison` supplies this result
  using the absorption equivalence from Milestone 1.
- `peelingOff_of_comparison` composes J with G. Its image centralizes
  the negative copy of C and therefore has the positive half-braiding.
  Forgetting to C gives a fully faithful braided functor. Equality of
  Frobenius–Perron dimensions makes it an equivalence.
- [AuxiliaryProduct.lean](PeelingOff/AuxiliaryProduct.lean) chooses S from Canon's Deligne product
  construction. [Theorem.lean](PeelingOff/Theorem.lean) assembles the result and specializes it
  to Canon's choice of T.
