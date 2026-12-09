import CannasHarness.CodexAIGCChapter30NativeCartanFixedLocus
import CannasHarness.CodexAIGCChapter30NativeNearbyFreeLevel

/-! The original scalar moment map on the original manifold: freeness
makes its derivative onto, and a proper zero level admits a compact
free, regular comparison band. No collar is presupposed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.Ch30NearbyFree

namespace CannasHarness.Smooth.Ch30NativeMoser

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The period-one positive moment convention on the actual ambient
manifold, in the same units as the native strip generator. -/
def NativePeriodOneMomentEquation (a : NativeCircleAction E M)
    (w : SymplecticForm E M) (μ : M → ℝ) : Prop :=
  ∀ (p : M) (v : E),
    Form.eval₂ w.form p ((2*Real.pi : ℝ) • a.generator p) v =
      (mfderiv IE IR μ p : E →L[ℝ] ℝ) v

/-- For the literal circle, the derivative of the actual scalar moment
is onto at every free point. This is a real rank-one consequence of
the generator-zero/fixed-locus theorem and symplectic nondegeneracy. -/
theorem nativePeriodOneMoment_regular_of_free (a : NativeCircleAction E M)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hEq : NativePeriodOneMomentEquation a w μ) (p : M)
    (hFree : ∀ g : Circle, a.act g p = p → g = 1) :
    Function.Surjective (mfderiv IE IR μ p : E →L[ℝ] ℝ) := by
  let D : E →L[ℝ] ℝ := mfderiv IE IR μ p
  have hD : D ≠ 0 := by
    intro hZ
    have hv (v : E) : D v = 0 := congrArg (fun L : E →L[ℝ] ℝ => L v) hZ
    have hX : (2*Real.pi : ℝ) • a.generator p = 0 :=
      w.isSymplectic.2.2 p _ (fun v => (hEq p v).trans (hv v))
    have hc : (2*Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    have hf : p ∈ a.fixedLocus :=
      (a.mem_fixedLocus_iff_generator_zero p).mpr ((smul_eq_zero.mp hX).resolve_left hc)
    have hh := congrArg (fun g : Circle => (g : ℂ)) (hFree (-1) (hf (-1)))
    have absurd : (-1 : ℂ) = 1 := by simpa using hh
    exact (by norm_num : (-1 : ℂ) ≠ 1) absurd
  have hNZ : ∃ v : E, D v ≠ 0 := by
    by_contra! hN
    apply hD
    apply ContinuousLinearMap.ext
    intro v
    exact hN v
  obtain ⟨v,hv⟩ := hNZ
  change Function.Surjective D
  intro y
  refine ⟨(y / D v) • v,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]

/-- The moment is invariant for the same actual circle action, in
the period-one convention. Alternation kills the derivative along
the entire actual circle orbit, not only at the zero level. -/
theorem nativePeriodOneMoment_invariant (a : NativeCircleAction E M)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hEq : NativePeriodOneMomentEquation a w μ) :
    ∀ g p, μ (a.act g p) = μ p := by
  intro g p
  let f : ℝ → ℝ := μ ∘ a.orbitCurve p
  have hf : Differentiable ℝ f :=
    (hμ.comp (a.orbitCurve_smooth p)).contDiff.differentiable (by simp)
  have hfd (t : ℝ) : deriv f t = 0 := by
    let q := a.orbitCurve p t
    let D : E →L[ℝ] ℝ := mfderiv IE IR μ q
    let X : E := a.generator q
    let c : ℝ := 2*Real.pi
    have hc : c ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    have hAlt : Form.eval₂ w.form q (c • X) (c • X) = 0 := by
      change w.form q ![c • X,c • X] = 0
      exact (w.form q).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have hZ : D (c • X) = 0 := (hEq q (c • X)).symm.trans hAlt
    have h0 : D X = 0 := by
      rw [map_smul,smul_eq_mul,mul_eq_zero] at hZ
      exact hZ.resolve_left hc
    have hd := mfderiv_comp t ((hμ q).mdifferentiableAt (by simp))
      ((a.orbitCurve_smooth p t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have H := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd
    change fderiv ℝ f t 1 = D
        ((mfderiv IR IE (a.orbitCurve p) t : ℝ →L[ℝ] E) (1:ℝ)) at H
    rw [a.timeAction_velocity] at H
    have H' : fderiv ℝ f t 1 = D X := H
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := f) (x := t)).symm.trans (H'.trans h0)
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  have he := is_const_of_deriv_eq_zero hf hfd t 0
  change μ (a.orbitCurve p t) = μ (a.orbitCurve p 0) at he
  rwa [a.orbitCurve_zero] at he

variable [T2Space M]

/-- Properness and freeness on the literal zero fiber produce an
actual compact closed band about zero consisting entirely of free,
regular points of that same ambient moment map. -/
theorem nativeProperFreeMoment_exists_regular_compact_band (a : NativeCircleAction E M)
    (w : SymplecticForm E M) (μ : M → ℝ) (hProper : IsProperMap μ)
    (hEq : NativePeriodOneMomentEquation a w μ)
    (hFree : ∀ p : M, μ p = 0 → ∀ g : Circle, a.act g p = p → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧
      IsCompact (μ ⁻¹' Set.Icc (-ε) ε) ∧
      ∀ p ∈ μ ⁻¹' Set.Icc (-ε) ε,
        (∀ g : Circle, a.act g p = p → g = 1) ∧
        Function.Surjective (mfderiv IE IR μ p : E →L[ℝ] ℝ) := by
  obtain ⟨r,hr,hFr⟩ := nativeCircleFreeZero_exists_interval a μ hProper hFree
  refine ⟨r/2,by positivity,hProper.isCompact_preimage isCompact_Icc,?_⟩
  intro p hp
  have habs : |μ p| ≤ r/2 := abs_le.mpr hp
  have hf := hFr (μ p) (habs.trans_lt (by linarith : r/2 < r)) p rfl
  exact ⟨hf,nativePeriodOneMoment_regular_of_free a w μ hEq p hf⟩

end CannasHarness.Smooth.Ch30NativeMoser
