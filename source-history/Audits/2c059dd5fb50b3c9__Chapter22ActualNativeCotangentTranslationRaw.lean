import CannasHarness.Chapter22ActualNativeCotangentTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
open scoped ContDiff Manifold Topology

namespace CannasHarness.Chapter22ActualNativeCotangentTranslationRaw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior Chapter22ActualNativeCotangentTranslation
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actualOriginalTranslation (a x y : Position) :
    nativeCotTranslate a (phaseRieszPack (x,y)) = phaseRieszPack (x+a,y) ∧
      nativeLinearMomentum (phaseRieszPack (x,y)) = rieszCovector y :=
  ⟨nativeCotTranslate_Riesz a (x,y),nativeLinearMomentum_Riesz (x,y)⟩

theorem actualLinearMomentumIdentity (a : Position) (q : NativeCotangent) (u : W) :
    nativeCanonicalTwo q
      ![(mfderiv IR IT (fun t : ℝ => nativeCotTranslate (t • a) q) 0 (1 : ℝ) : W),u] =
        mfderiv IT IR (nativeLinearHamiltonian a) q u := by
  rw [nativeCotTranslate_actual_generator,nativeLinearHamiltonian_contraction]

#print axioms actualOriginalTranslation
#print axioms actualLinearMomentumIdentity
end CannasHarness.Chapter22ActualNativeCotangentTranslationRaw
