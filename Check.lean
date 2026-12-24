import PeelingOff
import Lean.Elab.Print
import Lean.Util.CollectAxioms

/-!
# Verification of the peeling-off theorem

Check every named result against Lean's standard foundational axioms.
An unexpected dependency, including a proof placeholder, fails the command.
-/

open Lean Elab Command in
elab "#audit_axioms " decl:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo decl
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := (← Lean.collectAxioms name).filter fun a => !allowed.contains a
  unless unexpected.isEmpty do
    throwErrorAt decl "Unexpected axioms in {name}: {unexpected}"
  elabCommand (← `(#print axioms $decl:ident))

open PeelingOff

#check PeelingOffStatement
#check CentralEmbeddingGoal
#audit_axioms absorption_condensable
#audit_axioms diagonal_condensable
#audit_axioms absorption_dimension
#audit_axioms absorption_tensor
#audit_axioms absorption
#audit_axioms absorption_isMonoidal
#audit_axioms rightInduction_obj
#audit_axioms rightAbsorption_tensor
#audit_axioms rightAbsorption_isMonoidal
#audit_axioms product_nondegenerate
#audit_axioms local_fusion
#audit_axioms local_dimension
#audit_axioms centralEmbedding_of_comparison
#audit_axioms equivalence_of_central_embedding
#audit_axioms peelingOff_of_centralEmbedding

#check exists_ambient_embedding
#audit_axioms centerRestriction_monoidal
#audit_axioms centralize_pair_negative
#audit_axioms exists_center_extension
#audit_axioms ambientEmbedding
#audit_axioms AmbientEmbedding.centralizes
#audit_axioms AmbientEmbedding.restriction
#audit_axioms AmbientEmbedding.pairing
#audit_axioms canonicalAlgebra_iso
#audit_axioms AmbientEmbedding.diagonal
#audit_axioms exists_ambient_embedding

#check exists_local_embedding
#check peelingOff_of_comparison
#audit_axioms localLift
#audit_axioms localLift_full
#audit_axioms localLift_faithful
#audit_axioms localLift_additive
#audit_axioms localLift_linear
#audit_axioms localLiftUnit
#audit_axioms transport_cofork
#audit_axioms LocalTransport.first_leg
#audit_axioms LocalTransport.second_leg
#audit_axioms localLift_coequalizer
#audit_axioms localLift_braided
#audit_axioms localLift_unit
#audit_axioms localLift_tensorπ
#audit_axioms centralLocalFusion
#audit_axioms free_centralizes
#audit_axioms centralizes_freeNegative
#audit_axioms exists_local_embedding
#audit_axioms peelingOff_of_comparison

#check Schauenburg.K
#check Schauenburg.hasNegativeComparison
#audit_axioms Schauenburg.underlying
#audit_axioms Schauenburg.K
#audit_axioms Schauenburg.tensorπ_half
#audit_axioms Schauenburg.forget_K
#audit_axioms Schauenburg.underlying_monoidal
#audit_axioms Schauenburg.tensorπ_μ
#audit_axioms Schauenburg.K_monoidal
#audit_axioms Schauenburg.K_braided
#audit_axioms Schauenburg.K_additive
#audit_axioms Schauenburg.K_linear
#audit_axioms centralLocalNondegenerate
#audit_axioms comparison_full_faithful
#audit_axioms Schauenburg.K_full_faithful
#audit_axioms Schauenburg.push_braided
#audit_axioms Schauenburg.push_linear
#audit_axioms negative_transport
#audit_axioms Schauenburg.freeNegativeIso
#audit_axioms Schauenburg.freeNegative_transport
#audit_axioms Schauenburg.hasNegativeComparison
#audit_axioms withAuxiliaryProduct
#audit_axioms absorption_comparison

#check Schauenburg.equivalence
#audit_axioms Schauenburg.right_dimension
#audit_axioms Schauenburg.dimension
#audit_axioms Schauenburg.K_isEquivalence
#audit_axioms Schauenburg.equivalence

#check peelingOff
#check peelingOff_box
#audit_axioms peelingOff_box
#audit_axioms peelingOff
