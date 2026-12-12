import CannasHarness.Chapter28SurfaceMomentComparison
import CannasHarness.Chapter28OriginalMomentFiniteOrbits
import Mathlib.Geometry.Manifold.Diffeomorph

/-! ACTUAL global smooth moment-dependent Circle gauges on the ORIGINAL
surface. These are constructed global diffeomorphisms with explicit
inverse, not merely a formal group translation or supplied gauge law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCircleMomentGauge
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28SurfaceMomentComparison
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local notation "CI" => 𝓘(ℝ,CircleModel)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Literal original action at a moment-dependent angle. -/
def momentGauge (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (γ : ℝ → Circle) (p : M) : M := ψ.action (γ (H p)) p

theorem momentGauge_contMDiff (ψ : SmoothAction CircleModel Circle ℂ M)
    (H : M → ℝ) (hH : ContMDiff MI RI ∞ H) (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ) :
    ContMDiff MI MI ∞ (momentGauge ψ H γ) :=
  ψ.smooth.comp ((hγ.comp hH).prodMk contMDiff_id)

/-- The native original moment is preserved by the constructed global
gauge, directly from its literal original invariance. -/
theorem momentGauge_height (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (γ : ℝ → Circle) (p : M) : H (momentGauge ψ H γ p) = H p := hInv _ _

theorem momentGauge_equivariant (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (γ : ℝ → Circle) (u : Circle) (p : M) :
    momentGauge ψ H γ (ψ.action u p) = ψ.action u (momentGauge ψ H γ p) := by
  unfold momentGauge
  rw [hInv,← ψ.mul,← ψ.mul,mul_comm]

/-- This actual native global diffeomorphism and its explicit inverse
are CONSTRUCTED. No invertibility or flow-existence hypothesis occurs. -/
def momentGaugeDiffeomorph (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hH : ContMDiff MI RI ∞ H)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ) : M ≃ₘ⟮MI,MI⟯ M where
  toFun := momentGauge ψ H γ
  invFun := momentGauge ψ H (fun t ↦ (γ t)⁻¹)
  left_inv p := by
    unfold momentGauge
    rw [hInv,← ψ.mul,inv_mul_cancel,ψ.one]
  right_inv p := by
    unfold momentGauge
    rw [hInv,← ψ.mul,mul_inv_cancel,ψ.one]
  contMDiff_toFun := momentGauge_contMDiff ψ H hH γ hγ
  contMDiff_invFun := momentGauge_contMDiff ψ H hH _ hγ.inv

@[simp] theorem momentGaugeDiffeomorph_apply (ψ : SmoothAction CircleModel Circle ℂ M)
    (H : M → ℝ) (hH : ContMDiff MI RI ∞ H)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ) (p : M) :
    momentGaugeDiffeomorph ψ H hH hInv γ hγ p = ψ.action (γ (H p)) p := rfl

/-- At a critical point the native derivative of the variable gauge equals
the derivative of the ACTUAL constant-angle action. The variable-angle
term vanishes because the original Hamiltonian derivative vanishes. -/
theorem momentGauge_derivative_at_critical (ψ : SmoothAction CircleModel Circle ℂ M)
    (H : M → ℝ) (hH : ContMDiff MI RI ∞ H) (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ)
    (p : M) (hDH : (mfderiv MI RI H p : ℂ →L[ℝ] ℝ) = 0) :
    (mfderiv MI MI (momentGauge ψ H γ) p : ℂ →L[ℝ] ℂ) =
      (mfderiv MI MI (ψ.action (γ (H p))) p : ℂ →L[ℝ] ℂ) := by
  let g : M → Circle := γ ∘ H
  have hg : ContMDiff MI CI ∞ g := hγ.comp hH
  have hgd : (mfderiv MI CI g p : ℂ →L[ℝ] CircleModel) = 0 := by
    have hh := mfderiv_comp p (hγ.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))
    rw [hDH,ContinuousLinearMap.comp_zero] at hh
    exact hh
  let P : M → Circle × M := fun x ↦ (g x,x)
  let Q : M → Circle × M := fun x ↦ (g p,x)
  have hP : ContMDiff MI (ModelWithCorners.prod CI MI) ∞ P := hg.prodMk contMDiff_id
  have hQ : ContMDiff MI (ModelWithCorners.prod CI MI) ∞ Q := contMDiff_const.prodMk contMDiff_id
  have hdP : (mfderiv MI (ModelWithCorners.prod CI MI) P p : ℂ →L[ℝ] (CircleModel × ℂ)) =
      (mfderiv MI (ModelWithCorners.prod CI MI) Q p : ℂ →L[ℝ] (CircleModel × ℂ)) := by
    change mfderiv MI (ModelWithCorners.prod CI MI) (fun x ↦ (g x,id x)) p =
      mfderiv MI (ModelWithCorners.prod CI MI) (fun x ↦ ((fun _ : M ↦ g p) x,id x)) p
    rw [mfderiv_prodMk (hg.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,hgd,mfderiv_const]
  have hd₁ := mfderiv_comp p (ψ.smooth.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  have hd₂ := mfderiv_comp p (ψ.smooth.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))
  change (mfderiv MI MI (momentGauge ψ H γ) p : ℂ →L[ℝ] ℂ) = _ at hd₁
  change (mfderiv MI MI (ψ.action (γ (H p))) p : ℂ →L[ℝ] ℂ) = _ at hd₂
  rw [hd₁,hd₂,hdP]

variable [IsManifold MI ∞ M]

/-- The constructed global variable gauge preserves the native original
two-form at a fixed point, by its ACTUAL derivative and original action
invariance. No limiting or coordinate-normal-form assumption is needed. -/
theorem momentGauge_pullback_at_fixed (ψ : SmoothAction CircleModel Circle ℂ M)
    (η : SymplecticForm ℂ M) (hη : ψ.IsSymplectic η)
    (H : M → ℝ) (hH : ContMDiff MI RI ∞ H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ) (p : M)
    (hp : ∀ u : Circle, ψ.action u p = p) :
    Form.pullback (momentGauge ψ H γ) η.form p = η.form p := by
  have hDH := (original_moment_critical_iff_fixed ψ η H hHam p).mpr hp
  have hd := momentGauge_derivative_at_critical ψ H hH γ hγ p hDH
  have hpres := congrFun (hη (γ (H p))) p
  change (η.form (ψ.action (γ (H p)) p)).compContinuousLinearMap
    (mfderiv MI MI (ψ.action (γ (H p))) p) = η.form p at hpres
  change (η.form (ψ.action (γ (H p)) p)).compContinuousLinearMap
    (mfderiv MI MI (momentGauge ψ H γ) p) = η.form p
  rw [hd]
  exact hpres

/-- Arbitrary smooth moment-dependent ACTUAL Circle gauges are globally
symplectic on the original surface, including its singular fixed points.
No compactness, effectiveness or preselected chart is required. -/
theorem momentGauge_pullback (ψ : SmoothAction CircleModel Circle ℂ M)
    (η : SymplecticForm ℂ M) (hη : ψ.IsSymplectic η)
    (H : M → ℝ) (hH : ContMDiff MI RI ∞ H)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (γ : ℝ → Circle) (hγ : ContMDiff RI CI ∞ γ) :
    Form.pullback (momentGauge ψ H γ) η.form = η.form := by
  funext p
  by_cases hp : ∀ u : Circle, ψ.action u p = p
  · exact momentGauge_pullback_at_fixed ψ η hη H hH hHam γ hγ p hp
  · exact equivariant_moment_map_pullback_at_nonfixed ψ ψ η η H H
      (hH.of_le (by simp)) hHam hHam (momentGauge ψ H γ) univ isOpen_univ
      (momentGauge_contMDiff ψ H hH γ hγ).contMDiffOn
      (fun u q _ ↦ momentGauge_equivariant ψ H hInv γ u q)
      (fun q _ ↦ momentGauge_height ψ H hInv γ q) (mem_univ p) hp

end CannasHarness.Chapter28ActualCircleMomentGauge
