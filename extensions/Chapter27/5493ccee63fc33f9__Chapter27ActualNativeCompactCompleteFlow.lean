import CannasHarness.Chapter27ActualNativeClockGluing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Continuity jointly in actual initial point/time, genuine fixed
initial point, and actual native differentiability/ODE at EVERY time. -/
structure ActualNativeCompleteFlow (V : SmoothVectorField E M) where
  eval : M × ℝ → M
  joint : Continuous eval
  zero : ∀ x, eval (x,0) = x
  derivative : ∀ x, IsMIntegralCurve (I := IE) (fun t => eval (x,t)) V.atPoint

variable [T2Space M]

/-- Legitimate compact continuation to all signed times. Finite cover
gives one short radius; successive true native patches extend by a fixed
positive length in both directions. Uniqueness gives equality on the
whole overlap of ANY two patches. Evaluation at arbitrarily chosen
large-enough windows is consequently locally equal jointly to one
actual patch, with native time derivative preserved. No completeness
premise, no compact-background oracle, and no joined-C∞ claim. -/
theorem exists_actual_native_compact_complete_flow [CompactSpace M] [FiniteDimensional ℝ E]
    (V : SmoothVectorField E M) : Nonempty (ActualNativeCompleteFlow V) := by
  obtain ⟨d,hd,Φ,hΦc,hΦzero,hΦd⟩ := exists_actual_uniform_compact_short_flow V
  let Q : ActualNativeClockPatch V (-d) d := ⟨Φ,hΦc,hΦd⟩
  let r (n : ℕ) := d + (n : ℝ)*(d/2)
  have hrg (n : ℕ) : d ≤ r n := le_add_of_nonneg_right (by positivity)
  have hr (n : ℕ) : 0 < r n := hd.trans_le (hrg n)
  have h0 (n : ℕ) : (0 : ℝ) ∈ Ioo (-r n) (r n) := ⟨by linarith [hr n],hr n⟩
  have hsucc (n : ℕ) : r (n+1) = r n + d/2 := by
    simp only [r,Nat.cast_add,Nat.cast_one]
    ring
  have hP : ∀ n : ℕ, ∃ P : ActualNativeClockPatch V (-r n) (r n), ∀ x, P.eval (x,0) = x := by
    intro n
    induction n with
    | zero =>
      have hr0 : r 0 = d := by simp [r]
      rw [hr0]
      exact ⟨Q,hΦzero⟩
    | succ n ihn =>
      obtain ⟨P,hP0⟩ := ihn
      have hpun : d ≤ r n - (-r n) := by linarith [hrg n]
      obtain ⟨R,hR⟩ := actual_native_clock_extend_right V hd hpun P Q hΦzero
      have hrun : d ≤ (r n+d/2) - (-r n) := by linarith [hrg n]
      obtain ⟨S,hS⟩ := actual_native_clock_extend_left V hd hrun R Q hΦzero
      have hR0 (x : M) : R.eval (x,0) = x := (hR ⟨mem_univ _,h0 n⟩).trans (hP0 x)
      have hRmid : (0 : ℝ) ∈ Ioo (-r n) (r n+d/2) :=
        ⟨(h0 n).1,by linarith [hr n]⟩
      have hS0 (x : M) : S.eval (x,0) = x := (hS ⟨mem_univ _,hRmid⟩).trans (hR0 x)
      rw [hsucc,show -(r n + d/2) = -r n - d/2 by ring]
      exact ⟨S,hS0⟩
  choose P hP0 using hP
  have hcovers (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-r n) (r n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t|/(d/2))
    have hdiv := (div_lt_iff₀ (show 0 < d/2 by positivity)).mp hn
    exact ⟨n,abs_lt.mp (by dsimp [r]; linarith)⟩
  choose k hk using hcovers
  let L : M × ℝ → M := fun z => (P (k z.2)).eval z
  have hAgree (n m : ℕ) (x : M) (t : ℝ)
      (hn : t ∈ Ioo (-r n) (r n)) (hm : t ∈ Ioo (-r m) (r m)) :
      (P n).eval (x,t) = (P m).eval (x,t) := by
    let a := max (-r n) (-r m)
    let b := min (r n) (r m)
    have hp : Ioo a b ⊆ Ioo (-r n) (r n) := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hq : Ioo a b ⊆ Ioo (-r m) (r m) := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    have hab0 : (0 : ℝ) ∈ Ioo a b := ⟨max_lt (h0 n).1 (h0 m).1,lt_min (hr n) (hr m)⟩
    exact actual_native_flow_eq_on_interval V (fun s => (P n).eval (x,s)) (fun s => (P m).eval (x,s))
      a b 0 hab0 (((P n).derivative x).mono hp) (((P m).derivative x).mono hq)
      ((hP0 n x).trans (hP0 m x).symm) ⟨max_lt hn.1 hm.1,lt_min hn.2 hm.2⟩
  have hL (n : ℕ) : EqOn L (P n).eval (univ ×ˢ Ioo (-r n) (r n)) :=
    fun z hz => hAgree (k z.2) n z.1 z.2 (hk z.2) hz.2
  have hLc : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro z
    let n := k z.2
    have hz : z ∈ univ ×ˢ Ioo (-r n) (r n) := ⟨mem_univ _,hk z.2⟩
    have hN := (isOpen_univ.prod isOpen_Ioo).mem_nhds hz
    have he : L =ᶠ[𝓝 z] (P n).eval := Filter.mem_of_superset hN (fun _ h => hL n h)
    exact (((P n).joint z hz).continuousAt hN).congr_of_eventuallyEq he
  refine ⟨L,hLc,fun x => hP0 (k 0) x,?_⟩
  intro x t
  let n := k t
  have hn : t ∈ Ioo (-r n) (r n) := hk t
  have hN := isOpen_Ioo.mem_nhds hn
  have hEq : (fun s => L (x,s)) =ᶠ[𝓝 t] (fun s => (P n).eval (x,s)) :=
    Filter.mem_of_superset hN (fun _ hs => hL n ⟨mem_univ _,hs⟩)
  exact native_actual_tangent_congr V _ _ t (((P n).derivative x t hn).hasMFDerivAt hN) hEq

/-- Actual time addition by uniqueness of the ORIGINAL globally defined
and time-translated native curves. -/
theorem ActualNativeCompleteFlow.time_add {V : SmoothVectorField E M}
    (P : ActualNativeCompleteFlow V) (x : M) (s t : ℝ) :
    P.eval (x,s+t) = P.eval (P.eval (x,t),s) := by
  let γ : ℝ → M := fun u => P.eval (x,u+t)
  let η : ℝ → M := fun u => P.eval (P.eval (x,t),u)
  have hγ : IsMIntegralCurve (I := IE) γ V.atPoint := (P.derivative x).comp_add t
  have hη : IsMIntegralCurve (I := IE) η V.atPoint := P.derivative _
  have h0 : γ 0 = η 0 := by dsimp [γ,η]; rw [zero_add,P.zero]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (t₀ := 0) (native_field_contMDiff_one V) hγ hη h0) s

/-- Genuine continuous time-t homeomorphism and time-(-t) inverse,
both defined by evaluation of the actual global native ODE family. -/
def ActualNativeCompleteFlow.timeHomeomorph {V : SmoothVectorField E M}
    (P : ActualNativeCompleteFlow V) (t : ℝ) : M ≃ₜ M where
  toFun x := P.eval (x,t)
  invFun x := P.eval (x,-t)
  left_inv x := by
    change P.eval (P.eval (x,t),-t) = x
    rw [← P.time_add,neg_add_cancel,P.zero]
  right_inv x := by
    change P.eval (P.eval (x,-t),t) = x
    rw [← P.time_add,add_neg_cancel,P.zero]
  continuous_toFun := P.joint.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := P.joint.comp (continuous_id.prodMk continuous_const)

#print axioms ActualNativeCompleteFlow
#print axioms exists_actual_native_compact_complete_flow
#print axioms ActualNativeCompleteFlow.time_add
#print axioms ActualNativeCompleteFlow.timeHomeomorph
end CannasHarness.Smooth.Ch27NativeCompactFlow
