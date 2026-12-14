import CannasHarness.Chapter30MarkedAffineUniformPencil

/-! The literal inverse-contraction field on the actual open
invertible part of the joint clock space. The construction gives
both value and full clock/spatial derivative zero on the marked
slice, from the real vanishing derivative of the primitive.
No flow, cutoff or integration is part of the assertion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "Clock" => (X × ℝ)

def markedPencilInverse (B δ : X → Two) (z : Clock) : Cov →L[ℝ] X :=
  (markedPencilFlat B δ z).inverse

theorem markedPencilInverse_smoothOn [CompleteSpace E] [CompleteSpace N]
    {B δ : X → Two} {U : Set X} (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U) :
    ContDiffOn ℝ ∞ (markedPencilInverse B δ) (markedPencilLocus B δ U) := by
  intro z hz
  have hinv : (markedPencilFlat B δ z).IsInvertible := hz.2
  exact hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z
    ((markedPencilFlat_smoothOn hB hδ).mono inter_subset_left z hz)

def markedRelativeMoserVector (B δ : X → Two) (α : X → Cov) (z : Clock) : X :=
  markedPencilInverse B δ z (- α z.1)

theorem markedRelativeMoserVector_smoothOn [CompleteSpace E] [CompleteSpace N]
    {B δ : X → Two} {α : X → Cov} {U : Set X}
    (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (markedRelativeMoserVector B δ α) (markedPencilLocus B δ U) := by
  have hp : MapsTo (Prod.fst : Clock → X) (markedPencilLocus B δ U) U := fun _ hz => hz.1.1
  exact (markedPencilInverse_smoothOn hB hδ).clm_apply
    (hα.comp contDiff_fst.contDiffOn hp).neg

theorem markedRelativeMoserVector_contraction (B δ : X → Two) (α : X → Cov) {U : Set X}
    {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ U) (v : X) :
    markedAffinePencil B δ (p,t) ![markedRelativeMoserVector B δ α (p,t),v] = -α p v := by
  have hinv : (markedPencilFlat B δ (p,t)).IsInvertible := hp.2
  rw [← markedTwoContract_apply]
  change markedPencilFlat B δ (p,t) ((markedPencilFlat B δ (p,t)).inverse (-α p)) v = _
  rw [hinv.self_apply_inverse]
  rfl

theorem markedRelativeMoserVector_unique (B δ : X → Two) (α : X → Cov) {U : Set X}
    {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ U) {w : X}
    (hw : ∀ v : X, markedAffinePencil B δ (p,t) ![w,v] = -α p v) :
    w = markedRelativeMoserVector B δ α (p,t) := by
  have hinv : (markedPencilFlat B δ (p,t)).IsInvertible := hp.2
  apply hinv.injective
  apply ContinuousLinearMap.ext
  intro v
  change markedTwoContract (markedAffinePencil B δ (p,t)) w v =
    markedTwoContract (markedAffinePencil B δ (p,t)) (markedRelativeMoserVector B δ α (p,t)) v
  rw [markedTwoContract_apply,markedTwoContract_apply,hw,markedRelativeMoserVector_contraction B δ α hp]

theorem markedRelativeMoserVector_zero (B δ : X → Two) (α : X → Cov)
    {p : X} {t : ℝ} (hz : α p = 0) : markedRelativeMoserVector B δ α (p,t) = 0 := by
  change markedPencilInverse B δ (p,t) (- α p) = 0
  rw [hz,neg_zero,map_zero]

theorem markedRelativeMoserVector_jointZeroDerivative [CompleteSpace E] [CompleteSpace N]
    {B δ : X → Two} {α : X → Cov} {U : Set X}
    (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hδ : ContDiffOn ℝ ∞ δ U)
    {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ U)
    (hα₀ : α p = 0) (hα₁ : HasFDerivAt α (0 : X →L[ℝ] Cov) p) :
    HasFDerivAt (markedRelativeMoserVector B δ α) (0 : Clock →L[ℝ] X) (p,t) := by
  let F := markedPencilInverse B δ
  let D := markedPencilLocus B δ U
  have hD : IsOpen D := markedPencilLocus_isOpen hU hB hδ
  have hF : DifferentiableAt ℝ F (p,t) :=
    (((markedPencilInverse_smoothOn hB hδ) (p,t) hp).contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun z : Clock => -α z.1) (0 : Clock →L[ℝ] Cov) (p,t) := by
    have hFst : HasFDerivAt (Prod.fst : Clock → X) (ContinuousLinearMap.fst ℝ X ℝ) (p,t) :=
      hasFDerivAt_fst
    have h := (HasFDerivAt.comp (E := Clock) (F := X) (G := Cov) (p,t) hα₁ hFst).neg
    have hzero : -((0 : X →L[ℝ] Cov).comp (ContinuousLinearMap.fst ℝ X ℝ)) =
        (0 : Clock →L[ℝ] Cov) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [neg_apply,ContinuousLinearMap.comp_apply,zero_apply,neg_zero]
    exact h.congr_fderiv hzero
  have hfield := hF.hasFDerivAt.clm_apply hd
  have hzero : (F (p,t)).comp (0 : Clock →L[ℝ] Cov) +
        (fderiv ℝ F (p,t)).flip (-α p) = (0 : Clock →L[ℝ] X) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,
      ContinuousLinearMap.flip_apply,hα₀,neg_zero,map_zero,add_zero]
    rfl
  rw [hzero] at hfield
  exact hfield

section Action
variable {G : Type*} [Group G]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "R" => (splitLinearRepresentation ρ η)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]

theorem markedRelativeMoserVector_equivariant
    {B δ : X → Two} {α : X → Cov} {U : Set X}
    (hU : ∀ g : G, MapsTo (R g) U U)
    (hB : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, B (R g p) ![R g u,R g v] = B p ![u,v])
    (hδ : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, δ (R g p) ![R g u,R g v] = δ p ![u,v])
    (hα : ∀ (g : G) (p : X), p ∈ U → ∀ v : X, α (R g p) (R g v) = α p v)
    (g : G) {p : X} {t : ℝ} (hp : (p,t) ∈ markedPencilLocus B δ U) :
    markedRelativeMoserVector B δ α (R g p,t) = R g (markedRelativeMoserVector B δ α (p,t)) := by
  symm
  apply markedRelativeMoserVector_unique B δ α (markedPencilLocus_invariant ρ η hU hB hδ g hp)
  intro v
  obtain ⟨w,rfl⟩ := (R g).surjective v
  rw [markedAffinePencil_invariant ρ η hB hδ g hp.1.1,
    markedRelativeMoserVector_contraction B δ α hp,hα g p hp.1.1]

end Action
end Cannas.ActualCoisotropicAffine
