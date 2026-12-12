import CannasHarness.Chapter30ActualNativeSmoothAutonomousGerm
import CannasHarness.Chapter30ActualCompactlySupportedCompleteFlow

/-! The actual complete compact-support flow is genuinely jointly
smooth, first locally on a uniform signed interval, then everywhere
by a finite synchronized subdivision using the true flow law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

/-- If a true global native flow is already smooth for one uniform
signed interval, the actual flow law proves smoothness everywhere.
The number of equal subdivisions may depend on the point, and is
then kept fixed on a whole neighborhood of that point. -/
theorem actual_complete_flow_smooth_of_uniform_signed_smooth
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (ε : ℝ) (hε : 0<ε)
    (hP : ContMDiffOn IP IE ∞ P.eval (univ ×ˢ Ioo (-ε) ε)) :
    ContMDiff IP IE ∞ P.eval := by
  let D : Set (M×ℝ) := univ ×ˢ Ioo (-ε) ε
  have hD : IsOpen D := isOpen_univ.prod isOpen_Ioo
  let Φ : ℕ → M×ℝ → M :=
    Nat.rec Prod.fst (fun _ H z => P.eval (H z,z.2))
  have hΦs (n : ℕ) : ContMDiffOn IP IE ∞ (Φ n) D := by
    induction n with
    | zero => exact contMDiffOn_fst
    | succ n ih =>
      change ContMDiffOn IP IE ∞ (fun z => P.eval (Φ n z,z.2)) D
      refine hP.comp (ih.prodMk contMDiffOn_snd) ?_
      intro z hz
      exact ⟨mem_univ _,hz.2⟩
  have hΦ (n : ℕ) (q : M×ℝ) : Φ n q=P.eval (q.1,(n:ℝ)*q.2) := by
    induction n with
    | zero =>
      change q.1=P.eval (q.1,((0:ℕ):ℝ)*q.2)
      simp [P.zero]
    | succ n ih =>
      change P.eval (Φ n q,q.2)=P.eval (q.1,((n+1:ℕ):ℝ)*q.2)
      have hsum : q.2+(n:ℝ)*q.2=((n+1:ℕ):ℝ)*q.2 := by
        push_cast
        ring
      rw [ih,← P.time_add,hsum]
  intro q
  obtain ⟨n,hn⟩ := exists_nat_gt (|q.2|/ε)
  let N : ℕ := n+1
  have hN : 0<(N:ℝ) := by dsimp [N]; positivity
  have hlt : (n:ℝ)<(N:ℝ) := by exact_mod_cast (show n<N from Nat.lt_succ_self n)
  have hN' : |q.2|/ε<(N:ℝ) := hn.trans hlt
  let F : M×ℝ → M×ℝ := fun z => (z.1,z.2/(N:ℝ))
  have hF : ContMDiff IP IP ∞ F :=
    contMDiff_fst.prodMk (((contDiff_id.div_const (N:ℝ)).contMDiff).comp contMDiff_snd)
  have hFq : F q∈D := by
    refine ⟨mem_univ _,abs_lt.mp ?_⟩
    change |q.2/(N:ℝ)| < ε
    rw [abs_div,abs_of_pos hN]
    exact (div_lt_iff₀ hN).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hN')
  have hEq : Φ N ∘ F=P.eval := by
    funext z
    change Φ N (z.1,z.2/(N:ℝ))=P.eval z
    rw [hΦ N (z.1,z.2/(N:ℝ))]
    simp only
    have hmul : (N:ℝ)*(z.2/(N:ℝ))=z.2 := by field_simp [ne_of_gt hN]
    rw [hmul]
  rw [← hEq]
  exact ((hΦs N).contMDiffAt (hD.mem_nhds hFq)).comp q (hF q)

variable [FiniteDimensional ℝ E]

/-- The actual complete flow under genuine compact support is smooth
on a uniform signed interval. Finite local C∞ germs near the support
and the constant solution off it are compared to the actual complete
curve by native uniqueness, also at the support boundary. -/
theorem actual_compact_support_flow_uniform_signed_smooth
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (K : Set M) (hK : IsCompact K) (hV : ∀ x∉K,V.atPoint x=0) :
    ∃ ε > (0:ℝ), ContMDiffOn IP IE ∞ P.eval (univ ×ˢ Ioo (-ε) ε) := by
  classical
  choose W hW hpW d hd Γ hΓs hΓ0 hΓD using exists_actual_native_smooth_autonomous_germ V
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover W hW (fun x _ => mem_iUnion.mpr ⟨x,hpW x⟩)
  let R := insert (1:ℝ) (T.image d)
  have hR : R.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := R.min' hR
  have hε : 0<ε := by
    have hm : ε∈R := R.min'_mem hR
    rcases Finset.mem_insert.mp hm with h0 | hi
    · rw [h0]; exact zero_lt_one
    · obtain ⟨x,_hx,he⟩ := Finset.mem_image.mp hi
      rw [← he]
      exact hd x
  have hle (i : M) (hi : i∈T) : ε≤d i :=
    R.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  have h0 : (0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hPD (x : M) : IsMIntegralCurveOn (I:=IE) (fun t => P.eval (x,t)) V.atPoint (Ioo (-ε) ε) :=
    IsMIntegralCurve.isMIntegralCurveOn (P.derivative x) _
  refine ⟨ε,hε,?_⟩
  intro q hq
  by_cases hqK : q.1∈K
  · obtain ⟨j,hj,hqj⟩ := mem_iUnion₂.mp (hT hqK)
    let D := W j ×ˢ Ioo (-ε) ε
    have hD : IsOpen D := (hW j).prod isOpen_Ioo
    have hqD : q∈D := ⟨hqj,hq.2⟩
    have hsub : Ioo (-ε) ε⊆Ioo (-(d j)) (d j) :=
      Ioo_subset_Ioo (neg_le_neg (hle j hj)) (hle j hj)
    have hEq : P.eval =ᶠ[𝓝 q] Γ j := by
      filter_upwards [hD.mem_nhds hqD] with z hz
      exact actual_native_flow_eq_on_interval V (fun s => P.eval (z.1,s))
        (fun s => Γ j (z.1,s)) (-ε) ε 0 h0 (hPD z.1)
        ((hΓD j z.1 hz.1).mono hsub) ((P.zero z.1).trans (hΓ0 j z.1 hz.1).symm) hz.2
    have hΓs' := (hΓs j).mono (prod_mono_right hsub)
    exact ((hΓs'.contMDiffAt (hD.mem_nhds hqD)).congr_of_eventuallyEq hEq).contMDiffWithinAt
  · let D := Kᶜ ×ˢ Ioo (-ε) ε
    have hD : IsOpen D := hK.isClosed.isOpen_compl.prod isOpen_Ioo
    have hqD : q∈D := ⟨hqK,hq.2⟩
    have hEq : P.eval =ᶠ[𝓝 q] (@Prod.fst M ℝ) := by
      filter_upwards [hD.mem_nhds hqD] with z hz
      have hConst : IsMIntegralCurveOn (I:=IE) (fun _ : ℝ => z.1) V.atPoint (Ioo (-ε) ε) := by
        intro t _ht
        change HasMFDerivWithinAt IR IE (fun _ : ℝ => z.1) (Ioo (-ε) ε) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V.atPoint z.1))
        rw [hV z.1 hz.1,ContinuousLinearMap.smulRight_zero]
        exact (hasMFDerivAt_const (I:=IR) (I':=IE) z.1 t).hasMFDerivWithinAt
      exact actual_native_flow_eq_on_interval V (fun s => P.eval (z.1,s))
        (fun _ => z.1) (-ε) ε 0 h0 (hPD z.1) hConst (P.zero z.1) hz.2
    exact (contMDiffAt_fst.congr_of_eventuallyEq hEq).contMDiffWithinAt

/-- An actual globally smooth complete autonomous flow, for a genuine
compactly supported smooth tangent vector field on potentially
noncompact M. No trajectory or smooth dependence is input. -/
theorem actual_native_smooth_compactly_supported_complete_flow
    (V : SmoothVectorField E M) (hK : IsCompact (closure {p | V.atPoint p≠0})) :
    ∃ P : ActualNativeCompleteFlow V, ContMDiff IP IE ∞ P.eval := by
  obtain ⟨P⟩ := actual_native_support_closure_complete_flow V hK
  obtain ⟨ε,hε,hP⟩ := actual_compact_support_flow_uniform_signed_smooth V P _ hK
    (fun _ hx => not_ne_iff.mp (fun h => hx (subset_closure h)))
  exact ⟨P,actual_complete_flow_smooth_of_uniform_signed_smooth V P ε hε hP⟩

#print axioms actual_complete_flow_smooth_of_uniform_signed_smooth
#print axioms actual_compact_support_flow_uniform_signed_smooth
#print axioms actual_native_smooth_compactly_supported_complete_flow
end CannasHarness.Smooth.Ch30ActualCircleCoupling
