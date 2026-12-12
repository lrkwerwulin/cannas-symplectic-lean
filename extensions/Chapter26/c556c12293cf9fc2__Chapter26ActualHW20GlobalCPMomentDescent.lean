import CannasHarness.Chapter26ActualHW20GlobalCPLinearAction

/-! Global moment descent on the original CP, along the actual homogeneous
projection. Both the native differential and native adjoint equivariance
hold at every point. No choice of one affine pivot is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff InnerProductSpace
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "J" => 𝓘(ℝ,D →L[ℝ] ℝ)
variable (Φ : EuclideanSpace ℂ (Fin (n+1)) → D →L[ℝ] ℝ)
variable (hmul : ∀ (a : ℂ) (z : EuclideanSpace ℂ (Fin (n+1))), a ≠ 0 → z ≠ 0 → Φ (a • z) = Φ z)

def hw20CPDescendedMoment (p : P) : D →L[ℝ] ℝ := Φ (hw20CPSelectedRep p)

include hmul

theorem hw20CPDescendedMoment_projection (z : E) (hz : z ≠ 0) :
    hw20CPDescendedMoment (n := n) Φ (hw20CPProjection n z) = Φ z := by
  let p := hw20CPProjection n z
  obtain ⟨a, ha, he⟩ := (hw20CPProjection_eq_iff_scale (hw20CPSelectedRep p) z
    (hw20CPSelectedRep_nonzero p) hz).mp (hw20CPSelectedRep_projection p)
  change Φ (hw20CPSelectedRep p) = Φ z
  rw [← he,hmul a z ha hz]

theorem hw20CPDescendedMoment_smooth
    (hsmooth : ∀ z : E, z ≠ 0 → ContMDiffAt IE J ∞ Φ z) :
    ContMDiff IP J ∞ (hw20CPDescendedMoment (n := n) Φ) := by
  intro p
  obtain ⟨i, hi⟩ := hw20CP_pivot_exists p
  let s := hw20CPLocalSection i 1
  have hn : ∀ q : P, s q ≠ 0 := hw20CPLocalSection_ne_zero i 1 one_ne_zero
  have h : ContMDiffAt IP J ∞ (Φ ∘ s) p :=
    (hsmooth (s p) (hn p)).comp p (hw20CPLocalSection_contMDiffAt i 1 p hi)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hw20CPAffine i).open_source.mem_nhds hi] with w hw
  change hw20CPDescendedMoment (n := n) Φ w = Φ (s w)
  exact (congrArg (hw20CPDescendedMoment (n := n) Φ)
    (hw20CPLocalSection_right i 1 one_ne_zero w hw)).symm.trans
      (hw20CPDescendedMoment_projection Φ hmul _ (hn w))

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace D G]

theorem HW20ComplexLinearLift.projectiveAction_moment
    (L : HW20ComplexLinearLift n D G)
    (hsmooth : ∀ z : E, z ≠ 0 → ContMDiffAt IE J ∞ Φ z)
    (hequiv : ∀ (g : G) (z : E) (X : D), z ≠ 0 →
      Φ (L.linear g z) X = Φ z (adjointAtOne (D := D) g⁻¹ X))
    (hcontract : ∀ (X : D) (z u : E), z ≠ 0 →
      fderiv ℝ (fun w : E => Φ w X) z u =
        (homogeneousKernel z (L.homogeneousAction.fundamental X z) u).im) :
    IsMomentMap L.projectiveAction (hw20OriginalFubiniStudy n) (hw20CPDescendedMoment (n := n) Φ) := by
  have hs := hw20CPDescendedMoment_smooth Φ hmul hsmooth
  refine ⟨hs,?_,?_⟩
  · intro X p
    obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
    intro v
    let pr := hw20CPProjection n
    let μ := hw20CPDescendedMoment (n := n) Φ
    let f : P → ℝ := fun q => μ q X
    let b : E → ℝ := fun w => Φ w X
    let Lp : E →L[ℝ] F := mfderiv IE IP pr z
    have hSurj : Surjective Lp := hw20CPProjection_mfderiv_surjective z hz
    obtain ⟨u, rfl⟩ := hSurj v
    have hf : ContMDiff IP IR ∞ f := hs.clm_apply contMDiff_const
    have hp := (hw20CPProjection_contMDiffAt z hz).mdifferentiableAt (by simp)
    have hfc := mfderiv_comp z (hf.mdifferentiableAt (by simp)) hp
    have he : (f ∘ pr) =ᶠ[𝓝 z] b := by
      apply Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz)
      intro w hw
      exact congrArg (fun l : D →L[ℝ] ℝ => l X)
        (hw20CPDescendedMoment_projection Φ hmul w hw)
    have hd : (mfderiv IP IR f (pr z) : F →L[ℝ] ℝ) (Lp u) = fderiv ℝ b z u :=
      congrArg (fun H : E →L[ℝ] ℝ => H u)
        (hfc.symm.trans ((he.mfderiv_eq (I := IE) (I' := IR)).trans mfderiv_eq_fderiv))
    rw [L.projectiveAction_fundamental X z hz]
    exact hd.trans ((hcontract X z u hz).trans
      (hw20NativeCPFS_pair_on_projection z (L.homogeneousAction.fundamental X z) u hz).symm)
  · intro g p X
    obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
    change hw20CPDescendedMoment (n := n) Φ (L.projectiveMap g (hw20CPProjection n z)) X = _
    rw [L.projectiveMap_projection g z hz,
      hw20CPDescendedMoment_projection Φ hmul _ (L.nonzero g z hz),
      hw20CPDescendedMoment_projection Φ hmul z hz]
    exact hequiv g z X hz

omit hmul in
theorem hw20BookSquareNorm_contDiff : ContDiff ℝ ∞ (bookSquareNorm : E → ℝ) := by
  have h : (bookSquareNorm : E → ℝ) = fun z => Complex.reCLM (inner ℂ z z) :=
    funext (fun z => InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z)
  rw [h]
  exact Complex.reCLM.contDiff.comp
    (contDiff_id.inner ℂ (contDiff_id : ContDiff ℝ ∞ (id : E → E)))

#print axioms hw20CPDescendedMoment_projection
#print axioms hw20CPDescendedMoment_smooth
#print axioms HW20ComplexLinearLift.projectiveAction_moment
#print axioms hw20BookSquareNorm_contDiff
end CannasHarness.Smooth.Ch26HW20NativeCP
