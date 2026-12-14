import CannasHarness.Chapter30ActualCoisotropicNativeStabilizerRep

/-! Pull the two ambient stabilizer actions back to the actual
stabilizer on the common embedded manifold. Its derivative action
intertwines the literal derivative of each embedding, not a chosen
abstract marking. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFixedFibreJet
variable {G D W E Z M : Type*}
  [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)

/-- An equivariant map sends a literal stabilizer into the actual
stabilizer at the mapped point, using the same element of G. -/
def actualBookEquivariantStabilizerMap
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z) :
    a.stabilizer z →* b.stabilizer (f z) where
  toFun g := ⟨g.val,(he g.val z).symm.trans (congrArg f g.property)⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem actual_bookEquivariantStabilizerMap_continuous
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z) :
    Continuous (actualBookEquivariantStabilizerMap a b f he z) :=
  continuous_subtype_val.subtype_mk _

/-- An injective equivariant map identifies the literal original
stabilizers as subgroups of the same ambient G. -/
theorem actual_bookInjectiveEquivariant_stabilizer_eq
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (hf : Injective f)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z) :
    a.stabilizer z = b.stabilizer (f z) := by
  ext g
  change (a.action g z = z) ↔ (b.action g (f z) = f z)
  exact ⟨fun hg ↦ (he g z).symm.trans (congrArg f hg),fun hg ↦ hf ((he g z).trans hg)⟩

variable [FiniteDimensional ℝ E]

def actualBookAmbientRepOnSharedStabilizer
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z) :
    a.stabilizer z →* (E≃L[ℝ]E) :=
  (actualBookStabilizerFibreRep b (f z)).comp (actualBookEquivariantStabilizerMap a b f he z)

theorem actual_bookAmbientRepOnSharedStabilizer_apply
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z)
    (g : a.stabilizer z) (v : E) :
    actualBookAmbientRepOnSharedStabilizer a b f he z g v =
      (mfderiv IM IM (b.action g.val) (f z) : E→L[ℝ]E) v :=
  actual_bookStabilizerFibreRep_apply b (f z) (actualBookEquivariantStabilizerMap a b f he z g) v

theorem actual_bookAmbientRepOnSharedStabilizer_continuous
    [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z) :
    Continuous (fun q : a.stabilizer z × E ↦ actualBookAmbientRepOnSharedStabilizer a b f he z q.1 q.2) := by
  let j : a.stabilizer z→b.stabilizer (f z) := actualBookEquivariantStabilizerMap a b f he z
  have hj : Continuous j := actual_bookEquivariantStabilizerMap_continuous a b f he z
  exact (actual_bookStabilizerFibreRep_continuous b (f z)).comp ((hj.comp continuous_fst).prodMk continuous_snd)

/-- Genuine functoriality of tangent vectors for the actual smooth
equivariant map. In the embedding application its derivative is
the real inclusion of the common marked tangent. -/
theorem actual_bookEquivariantEmbedding_sharedJet_natural [FiniteDimensional ℝ W]
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M) (f : Z→M)
    (hf : ContMDiff IZ IM ∞ f)
    (he : ∀ g z, f (a.action g z) = b.action g (f z)) (z : Z)
    (g : a.stabilizer z) (v : W) :
    (mfderiv IZ IM f z : W→L[ℝ]E) (actualBookStabilizerFibreRep a z g v) =
      actualBookAmbientRepOnSharedStabilizer a b f he z g ((mfderiv IZ IM f z : W→L[ℝ]E) v) := by
  let p := a.action g.val
  let q := b.action g.val
  have hp : MDifferentiableAt IZ IZ p z :=
    (actual_bookActionSlice_contMDiff a g.val).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt IM IM q (f z) :=
    (actual_bookActionSlice_contMDiff b g.val).mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt IZ IM f z := hf.mdifferentiableAt (by simp)
  have hleft := mfderiv_comp_apply_of_eq (f:=p) (g:=f) (x:=z) (y:=z)
    hfst hp g.property v
  have hright := mfderiv_comp_apply (f:=f) (g:=q) (x:=z) hq hfst v
  have hEq : f ∘ p = q ∘ f := funext (he g.val)
  rw [hEq] at hleft
  rw [actual_bookStabilizerFibreRep_apply,actual_bookAmbientRepOnSharedStabilizer_apply]
  exact hleft.symm.trans hright

#print axioms actual_bookInjectiveEquivariant_stabilizer_eq
#print axioms actual_bookEquivariantStabilizerMap_continuous
#print axioms actual_bookAmbientRepOnSharedStabilizer_continuous
#print axioms actual_bookEquivariantEmbedding_sharedJet_natural
end CannasHarness.Smooth.Ch30ActualFixedFibreJet
