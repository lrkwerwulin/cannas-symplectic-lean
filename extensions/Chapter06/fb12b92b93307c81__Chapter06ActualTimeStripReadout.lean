import CannasHarness.Chapter06TimeFieldCompactCutoff
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
def evaluatedTimeSlice {Y : SmoothVectorField (E×ℝ) (M×ℝ)}
    (P : ActualNativeCompleteFlow Y) (t s : ℝ) (x : M) : M×ℝ := P.eval ((x,s),t-s)
theorem evaluatedTimeSlice_derivative {Y : SmoothVectorField (E×ℝ) (M×ℝ)}
    (P : ActualNativeCompleteFlow Y) (t s : ℝ) (x : M) :
    HasMFDerivAt IR IF (fun r => evaluatedTimeSlice P r s x) t
      (timeLine (D:=E×ℝ) (Y.atPoint (evaluatedTimeSlice P t s x))) := by
  have hT : HasMFDerivAt IR IR (fun r : ℝ => r-s) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const s).hasMFDerivAt
  apply ((P.derivative (x,s) (t-s)).comp t hT).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro u
  rfl
theorem evaluatedTimeSlice_fst_derivative {Y : SmoothVectorField (E×ℝ) (M×ℝ)}
    (P : ActualNativeCompleteFlow Y) (t s : ℝ) (x : M) :
    HasMFDerivAt IR IE (fun r => (evaluatedTimeSlice P r s x).1) t
      (timeLine (D:=E) (show E from (show E×ℝ from Y.atPoint (evaluatedTimeSlice P t s x)).1)) := by
  have hP : HasMFDerivAt IF IE (Prod.fst : M×ℝ → M) (evaluatedTimeSlice P t s x)
      (ContinuousLinearMap.fst ℝ E ℝ) := by rw [modelWithCornersSelf_prod]; exact hasMFDerivAt_fst _
  apply (hP.comp t (evaluatedTimeSlice_derivative P t s x)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro u
  rfl
theorem evaluatedTimeSlice_snd_derivative {Y : SmoothVectorField (E×ℝ) (M×ℝ)}
    (P : ActualNativeCompleteFlow Y) (t s : ℝ) (x : M) :
    HasMFDerivAt IR IR (fun r => (evaluatedTimeSlice P r s x).2) t
      (timeLine (D:=ℝ) ((show E×ℝ from Y.atPoint (evaluatedTimeSlice P t s x)).2)) := by
  have hP : HasMFDerivAt IF IR (Prod.snd : M×ℝ → ℝ) (evaluatedTimeSlice P t s x)
      (ContinuousLinearMap.snd ℝ E ℝ) := by rw [modelWithCornersSelf_prod]; exact hasMFDerivAt_snd _
  apply (hP.comp t (evaluatedTimeSlice_derivative P t s x)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro u
  rfl
variable [T2Space M]
theorem cutTimeSuspension_outside
    (V : ActualTimeField E M) (hV : SmoothTimeField V) {a : ℝ} (ha : 0<a)
    {K : Set M} (hSpace : ∀ t∈Icc (-(2*a)) (2*a), ∀ p∉K,V t p=0)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c)
    (P : ActualNativeCompleteFlow (cutTimeSuspension V hV c hc ha))
    (Q : ActualNativeCompleteFlow (scalarTimeField (stripTimeBump ha) (stripTimeBump ha).contDiff))
    (x : M) (hx : x∉K) (s u : ℝ) : (P.eval ((x,s),u)).1=x := by
  let γ : ℝ→M×ℝ := fun r => (x,Q.eval (s,c x*r))
  have hγ : IsMIntegralCurve (I:=IF) γ (cutTimeSuspension V hV c hc ha).atPoint := by
    intro r
    let t := Q.eval (s,c x*r)
    have hL : HasMFDerivAt IR IR (fun r => c x*r) r (timeLine (D:=ℝ) (c x)) := by
      apply ((hasFDerivAt_id r).const_smul (c x)).hasMFDerivAt.congr_mfderiv
      apply ContinuousLinearMap.ext
      intro w
      change c x * (show ℝ from w) = (show ℝ from w) * c x
      exact mul_comm _ _
    have h := (hasMFDerivAt_const (I:=IR) (I':=IE) x r).prodMk ((Q.derivative s (c x*r)).comp r hL)
    rw [←modelWithCornersSelf_prod] at h
    apply h.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro w
    let u : ℝ := w
    have hZ : stripTimeBump ha t • V t x=0 := by
      by_cases ht : t∈Icc (-(2*a)) (2*a)
      · rw [hSpace t ht x hx,smul_zero]
      · rw [stripTimeBump_zero ha ht,zero_smul]
    change ((0:E),(u • c x) • stripTimeBump ha t)=
      u • (show E×ℝ from (cutTimeSuspension V hV c hc ha).atPoint (x,t))
    rw [cutTimeSuspension_eval]
    apply Prod.ext
    · change (0:E)=u • (stripTimeBump ha t • V t x)
      rw [hZ,smul_zero]
    · change (u*c x)*stripTimeBump ha t = u*((stripTimeBump ha t)*c x)
      rw [mul_assoc,mul_comm (c x)]
  have h0 : P.eval ((x,s),0)=γ 0 := by simp [γ,P.zero,Q.zero]
  have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0)
    ((cutTimeSuspension V hV c hc ha).smooth.of_le (by simp)) (P.derivative (x,s)) hγ h0
  exact congrArg Prod.fst (congrFun he u)
theorem cutTimeSuspension_inside
    (V : ActualTimeField E M) (hV : SmoothTimeField V) {a : ℝ} (ha : 0<a)
    {K : Set M} (hSpace : ∀ t∈Icc (-(2*a)) (2*a), ∀ p∉K,V t p=0)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c)
    (P : ActualNativeCompleteFlow (cutTimeSuspension V hV c hc ha))
    (Q : ActualNativeCompleteFlow (scalarTimeField (stripTimeBump ha) (stripTimeBump ha).contDiff))
    (x : M) (hx : x∈K) (s u : ℝ) : (P.eval ((x,s),u)).1∈K := by
  by_contra hn
  let q := P.eval ((x,s),u)
  have h := cutTimeSuspension_outside V hV ha hSpace c hc P Q q.1 hn q.2 (-u)
  have hinv : P.eval (q,-u)=(x,s) := by
    change P.eval (P.eval ((x,s),u),-u)=(x,s)
    rw [← P.time_add,neg_add_cancel,P.zero]
  rw [show (q.1,q.2)=q from rfl,hinv] at h
  exact hn (h ▸ hx)
theorem cutTimeSuspension_true_clock
    (V : ActualTimeField E M) (hV : SmoothTimeField V) {a : ℝ} (ha : 0<a)
    {K : Set M} (hSpace : ∀ t∈Icc (-(2*a)) (2*a), ∀ p∉K,V t p=0)
    (c : M→ℝ) (hc : ContMDiff IE IR ∞ c) (hc1 : ∀ x∈K,c x=1)
    (P : ActualNativeCompleteFlow (cutTimeSuspension V hV c hc ha))
    (Q : ActualNativeCompleteFlow (scalarTimeField (stripTimeBump ha) (stripTimeBump ha).contDiff))
    (x : M) (hx : x∈K) {s t : ℝ} (hs : s∈Ioo (-a) a) (ht : t∈Ioo (-a) a) :
    (evaluatedTimeSlice P t s x).2=t := by
  let C := scalarTimeField (stripTimeBump ha) (stripTimeBump ha).contDiff
  have hγ : IsMIntegralCurveOn (I:=IR) (fun r => (evaluatedTimeSlice P r s x).2)
      C.atPoint (Ioo (-a) a) := by
    intro r hr
    have h := evaluatedTimeSlice_snd_derivative P r s x
    have hI : (evaluatedTimeSlice P r s x).1 ∈ K :=
      cutTimeSuspension_inside V hV ha hSpace c hc P Q x hx s (r-s)
    have hD : (show E×ℝ from (cutTimeSuspension V hV c hc ha).atPoint
        (evaluatedTimeSlice P r s x)).2=stripTimeBump ha (evaluatedTimeSlice P r s x).2 := by
      rw [cutTimeSuspension_eval]
      change stripTimeBump ha (evaluatedTimeSlice P r s x).2 *
        c (evaluatedTimeSlice P r s x).1=stripTimeBump ha (evaluatedTimeSlice P r s x).2
      rw [hc1 _ hI,mul_one]
    rw [hD] at h
    exact h.hasMFDerivWithinAt
  have hη : IsMIntegralCurveOn (I:=IR) (id : ℝ→ℝ) C.atPoint (Ioo (-a) a) := by
    intro r hr
    have h := (hasMFDerivAt_id (I:=IR) (x:=r)).hasMFDerivWithinAt (s:=Ioo (-a) a)
    apply h.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    change (show ℝ from u)=(show ℝ from u)*stripTimeBump ha r
    rw [stripTimeBump_one ha hr,mul_one]
  have h0 : (evaluatedTimeSlice P s s x).2=id s := by simp [evaluatedTimeSlice,P.zero]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hs
    (C.smooth.of_le (by simp)) hγ hη h0 ht
#print axioms cutTimeSuspension_outside
#print axioms cutTimeSuspension_true_clock
end CannasHarness.Smooth.Ch06ActualTimeFlow
