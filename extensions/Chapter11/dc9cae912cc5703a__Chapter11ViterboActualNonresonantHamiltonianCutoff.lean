import CannasHarness.Chapter11ViterboActualQuadraticTailGradient
import CannasHarness.Chapter07ActualCompactSpatialCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Construct an actual globally smooth Hamiltonian equal to any
prescribed smooth local model near a compact set, with calibrated
quadratic tail and nonresonant frequencies for any positive period.
This is an analytic construction, not a minimax or trapping claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNonresonantHamiltonianCutoff
open CannasHarness.Chapter07ActualCompactSpatialCutoff Ch11ViterboActualQuadraticTailGradient

def actualViterboOddSlope (T : ℝ) (n : ℕ) : ℝ :=
  (2*(n:ℝ)+1)*Real.pi/T

theorem actual_viterbo_odd_slope_pos (T : ℝ) (hT : 0<T) (n : ℕ) :
    0<actualViterboOddSlope T n := by
  unfold actualViterboOddSlope
  positivity

theorem actual_viterbo_odd_slope_nonresonant (T : ℝ) (hT : 0<T) (n : ℕ) :
    ∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠actualViterboOddSlope T n*T := by
  intro m hm
  unfold actualViterboOddSlope at hm
  rw [div_mul_cancel₀ _ hT.ne'] at hm
  have he : (m:ℝ)*2=2*(n:ℝ)+1 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linear_combination hm
  have hz : m*2=2*(n:ℤ)+1 := by exact_mod_cast he
  omega

theorem actual_viterbo_exists_large_nonresonant_shift (T : ℝ) (hT : 0<T) (L : ℝ≥0) :
    ∃ k : ℝ≥0,L<k ∧ ∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T := by
  have hπ : 0<2*Real.pi := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((L:ℝ)*T/(2*Real.pi))
  refine ⟨⟨actualViterboOddSlope T n,(actual_viterbo_odd_slope_pos T hT n).le⟩,?_ ,
    actual_viterbo_odd_slope_nonresonant T hT n⟩
  apply NNReal.coe_lt_coe.mp
  change (L:ℝ)<(2*(n:ℝ)+1)*Real.pi/T
  have hn' := (div_lt_iff₀ hπ).mp hn
  exact (lt_div_iff₀ hT).mpr (by linarith only [hn',Real.pi_pos])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_viterbo_local_model_has_global_smooth_quadratic_tail
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (g : E→ℝ) (hG : ContDiffOn ℝ ∞ g W) (ell : ℝ≥0) :
    ∃ (U : Set E) (f : E→ℝ), IsOpen U ∧ K⊆U ∧ ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ tsupport f⊆W ∧
      EqOn (actualViterboQuadraticTailHamiltonian ell f) g U := by
  obtain ⟨U,χ,hU,hKU,hχ,hχK,hχW,hχOne⟩ := exists_actual_model_compact_cutoff hK hW hKW
  let Q : E→ℝ := fun x=>((ell:ℝ)/2)*‖x‖^2
  let f : E→ℝ := fun x=>χ x*(g x-Q x)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul (contDiff_norm_sq ℝ (E:=E))
  have hF : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈W
    · exact hχ.contDiffAt.mul ((hG.contDiffAt (hW.mem_nhds hx)).sub hQ.contDiffAt)
    · have hNot : x∉tsupport χ := fun h=>hx (hχW h)
      have hn : (tsupport χ)ᶜ∈𝓝 x := (isClosed_closure : IsClosed (tsupport χ)).isOpen_compl.mem_nhds hNot
      have he : f=ᶠ[𝓝 x] (fun _ : E=>0) := by
        filter_upwards [hn] with y hy
        have hz : χ y=0 := by
          by_contra hne
          exact hy (subset_closure hne)
        change χ y*(g y-Q y)=0
        rw [hz,zero_mul]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq he
  refine ⟨U,f,hU,hKU,hF,hχK.mul_right,tsupport_mul_subset_left.trans hχW,?_⟩
  intro x hx
  change χ x*(g x-Q x)+Q x=g x
  rw [hχOne x hx,one_mul,sub_add_cancel]

theorem actual_viterbo_analytic_hamiltonian_initialization
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (g : E→ℝ) (hG : ContDiffOn ℝ ∞ g W) (T : ℝ) (hT : 0<T) :
    ∃ (U : Set E) (H : E→ℝ) (p : E→E) (ell L k : ℝ≥0) (B : ℝ),
      IsOpen U ∧ K⊆U ∧ EqOn H g U ∧ ContDiff ℝ ∞ H ∧
      (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧ LipschitzWith L p ∧ L<k ∧
      (0:ℝ)<ell ∧ (k:ℝ)+(ell:ℝ)≠0 ∧ (∀ x,‖p x-(ell:ℝ)•x‖≤B) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(ell:ℝ)*T) ∧
      ∃ C : Set E,IsCompact C ∧ C⊆W ∧
        ∀ x∉C, H x=((ell:ℝ)/2)*‖x‖^2 ∧ p x=(ell:ℝ)•x := by
  let ell : ℝ≥0 := ⟨actualViterboOddSlope T 0,(actual_viterbo_odd_slope_pos T hT 0).le⟩
  have he : (0:ℝ)<ell := actual_viterbo_odd_slope_pos T hT 0
  obtain ⟨U,f,hU,hKU,hF,hS,hW',hAgree⟩ :=
    actual_viterbo_local_model_has_global_smooth_quadratic_tail hK hW hKW g hG ell
  let H := actualViterboQuadraticTailHamiltonian ell f
  let p := actualViterboQuadraticTailGradient ell f
  have hC : ContDiff ℝ ∞ H := hF.add (contDiff_const.mul (contDiff_norm_sq ℝ (E:=E)))
  obtain ⟨hD,⟨L,hL⟩,⟨B,hB⟩,hExt⟩ := actual_viterbo_quadratic_tail_analytic_hypotheses ell f hF hS
  obtain ⟨k,hBk,hNk⟩ := actual_viterbo_exists_large_nonresonant_shift T hT L
  refine ⟨U,H,p,ell,L,k,B,hU,hKU,hAgree,hC,hD,hL,hBk,he,?_,hB,hNk,
    actual_viterbo_odd_slope_nonresonant T hT 0,tsupport f,hS,hW',hExt⟩
  exact (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg k) he).ne'

#print axioms actual_viterbo_odd_slope_nonresonant
#print axioms actual_viterbo_analytic_hamiltonian_initialization
end CannasHarness.Smooth.Ch11ViterboActualNonresonantHamiltonianCutoff
