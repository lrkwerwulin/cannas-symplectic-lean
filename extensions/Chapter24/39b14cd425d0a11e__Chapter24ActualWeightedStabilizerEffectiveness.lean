import CannasHarness.Chapter24ActualWeightedStabilizerRepresentation
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Cannas da Silva §24.5: kernel of the actual selected local
stabilizer representation and effectiveness of that exact small-ball action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Filter Function Topology

namespace CannasHarness.Chapter24ActualWeightedStabilizerEffectiveness

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedStabilizerRepresentation

variable {n : ℕ}

theorem actualWeightedStabilizerRep_eq_one_iff (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    actualWeightedStabilizerRepresentation w i v g = 1 ↔
      ∀ j : Fin n, ((g.val.val : ℂˣ) : ℂ) ^ w j = 1 := by
  constructor
  · intro h j
    by_cases hj : j = i
    · subst j
      exact (mem_rootsOfUnity' (w i) g.val.val).mp g.val.property
    · have htest := congrArg (fun A : Transverse i ≃L[ℂ] Transverse i =>
        A (fun _ => (1 : ℂ)) ⟨j,hj⟩) h
      change actualWeightedResidualLinear w i g.val (fun _ => (1 : ℂ)) ⟨j,hj⟩ = 1 at htest
      rw [actualWeightedResidualLinear_apply, residualScale, mul_one] at htest
      exact htest
  · intro h
    apply ContinuousLinearEquiv.ext
    funext x
    change actualWeightedResidualLinear w i g.val x = x
    rw [actualWeightedResidualLinear_apply]
    funext t
    change ((g.val.val : ℂˣ) : ℂ) ^ w t.val * x t = x t
    rw [h t.val,one_mul]

theorem actualWeightedStabilizerRep_kernel_gcd (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    actualWeightedStabilizerRepresentation w i v g = 1 ↔
      ((g.val.val : ℂˣ) : ℂ) ^ Finset.univ.gcd w = 1 := by
  rw [actualWeightedStabilizerRep_eq_one_iff]
  let u : ℂˣ := g.val.val
  have hp (k : ℕ) : orderOf u ∣ k ↔ ((u : ℂˣ) : ℂ)^k = 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      exact congrArg (fun z : ℂˣ => (z : ℂ)) h
    · intro h
      exact Units.ext h
  constructor
  · intro h
    exact (hp _).1 (Finset.dvd_gcd (fun j _ => (hp _).2 (h j)))
  · intro h j
    exact (hp _).1 (dvd_trans ((hp _).2 h) (Finset.gcd_dvd (f := w) (Finset.mem_univ j)))

/-- A nontrivial common divisor produces its literal nonidentity
complex root, already a unit fixing every affine coordinate. -/
private theorem nontrivial_weight_root_witness (d : ℕ) (hd : d ≠ 0) (hd1 : d ≠ 1) :
    ∃ a : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ a^d = 1 := by
  let z : ℂ := 2 * Real.pi * Complex.I / (d : ℂ)
  let a := Complex.exp z
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ha : a ≠ 1 := by
    intro h
    have ht : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (d : ℂ)) = 1 := by
      simpa [a,z] using h
    exact hd1 (Nat.dvd_one.mp ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) hd).mp ht))
  have hz : (d : ℂ) * z = 2 * Real.pi * Complex.I := by
    dsimp [z]
    rw [mul_comm (d : ℂ),div_mul_cancel₀ _ hdc]
  have hpow : a^d = 1 := by
    change (Complex.exp z)^d = 1
    rw [← Complex.exp_nat_mul,hz,Complex.exp_two_pi_mul_I]
  exact ⟨a,Complex.exp_ne_zero _,ha,hpow⟩

theorem actualWeightedStabilizerRep_faithful_iff (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) :
    Injective (actualWeightedStabilizerRepresentation w i v) ↔ Finset.univ.gcd w = 1 := by
  let d := Finset.univ.gcd w
  let F := actualWeightedStabilizerRepresentation w i v
  have hdiv (j : Fin n) : d ∣ w j := Finset.gcd_dvd (f := w) (Finset.mem_univ j)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (hdiv i) hi
  constructor
  · intro hF
    by_contra hn
    obtain ⟨a,ha,ha₁,haD⟩ := nontrivial_weight_root_witness d hd.ne' hn
    have hw (j : Fin n) : a ^ w j = 1 := by
      obtain ⟨k,hk⟩ := hdiv j
      rw [hk,pow_mul,haD,one_pow]
    let u : ℂˣ := Units.mk0 a ha
    let g : Residual w i := ⟨u,(mem_rootsOfUnity' (w i) u).2 (hw i)⟩
    have hg : g ∈ actualWeightedAffineStabilizer w i v := by
      apply (actualWeightedAffineStabilizer_mem w i v g).2
      funext t
      change a ^ w t.val * v t = v t
      rw [hw t.val,one_mul]
    let s : actualWeightedAffineStabilizer w i v := ⟨g,hg⟩
    have hrep : F s = 1 := (actualWeightedStabilizerRep_kernel_gcd w i v s).2 haD
    have he : s = 1 := (injective_iff_map_eq_one F).1 hF s hrep
    exact ha₁ (congrArg (fun p : actualWeightedAffineStabilizer w i v => ((p.val.val : ℂˣ) : ℂ)) he)
  · intro h
    apply (injective_iff_map_eq_one F).2
    intro g hg
    have hu := (actualWeightedStabilizerRep_kernel_gcd w i v g).1 hg
    rw [h,pow_one] at hu
    exact Subtype.ext (Subtype.ext (Units.ext hu))

/-- Fixing the whole genuine positive-radius ball is equivalent to
identity of the exact derivative at its original center, without
requiring the original full orbit stabilizer to be trivial. -/
theorem actualWeightedStabilizerBall_fixes_iff_rep_one (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hr : 0 < r)
    (g : actualWeightedAffineStabilizer w i v) :
    letI := actualWeightedStabilizerBallAction w i hi v r
    (∀ x : ActualWeightedStabilizerBall i v r, g • x = x) ↔
      actualWeightedStabilizerRepresentation w i v g = 1 := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  constructor
  · intro h
    have he : residualScale w i g.val =ᶠ[𝓝 v] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr : v ∈ Metric.ball v r)] with x hx
      exact congrArg Subtype.val (h ⟨x,hx⟩)
    have hD := he.fderiv_eq (𝕜 := ℂ)
    rw [actualWeightedStabilizer_fderiv w i v g,fderiv_id] at hD
    apply ContinuousLinearEquiv.ext
    funext x
    exact congrArg (fun A : Transverse i →L[ℂ] Transverse i => A x) hD
  · intro h x
    apply Subtype.ext
    change residualScale w i g.val x.val = x.val
    have he := congrArg (fun A : Transverse i ≃L[ℂ] Transverse i => A x.val) h
    change actualWeightedResidualLinear w i g.val x.val = x.val at he
    rwa [actualWeightedResidualLinear_apply] at he

theorem actualWeightedStabilizerBall_effective_iff (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v : Transverse i) (r : ℝ) (hr : 0 < r) :
    letI := actualWeightedStabilizerBallAction w i hi v r
    FaithfulSMul (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) ↔
      Finset.univ.gcd w = 1 := by
  letI := actualWeightedStabilizerBallAction w i hi v r
  rw [← actualWeightedStabilizerRep_faithful_iff w i hi v,faithfulSMul_iff,
    injective_iff_map_eq_one]
  exact forall_congr' fun g => imp_congr_left (actualWeightedStabilizerBall_fixes_iff_rep_one w i hi v r hr g)

#print axioms actualWeightedStabilizerRep_eq_one_iff
#print axioms actualWeightedStabilizerRep_kernel_gcd
#print axioms actualWeightedStabilizerRep_faithful_iff
#print axioms actualWeightedStabilizerBall_fixes_iff_rep_one
#print axioms actualWeightedStabilizerBall_effective_iff

end CannasHarness.Chapter24ActualWeightedStabilizerEffectiveness
