import CannasHarness.Chapter11HoferNativeUniformReturnTimeBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-! Actual action and positive period spectra for the original
normalized Reeb field on a compact contact manifold. An attained
minimum is conditional on a nonempty spectrum. No orbit existence
is inferred from compactness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open scoped Manifold ContDiff
open Set Function MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferActionSpectrum
open Ch27NativeCompactFlow Ch30ActualCircleCoupling Ch11HoferNativeUniformReturnTimeBound
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Genuine integration of the original covector on the actual native
derivative of the loop parameterization, preserving its orientation. -/
def nativeTrajectoryContactAction (α : Form E M 1) (γ : ℝ→M) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))

/-- By normalization, the actual Reeb integral along any segment is
exactly its signed elapsed time. No primitive or integral supplier. -/
theorem actual_native_reeb_segment_action_eq_elapsed
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint) (T : ℝ) :
    nativeTrajectoryContactAction α γ T=T := by
  have hOne (t : ℝ) : Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))=1 := by
    let L : ℝ→L[ℝ]ℝ := 1
    let D : ℝ→L[ℝ]E := mfderiv IR IE γ t
    let V : E := R.atPoint (γ t)
    have hD : D=L.smulRight V := (hγ t).mfderiv
    have hvel : D (1:ℝ)=V := by
      rw [hD,ContinuousLinearMap.smulRight_apply,show L 1=1 from rfl,one_smul]
    change Form.eval₁ α (γ t) (D 1)=1
    rw [hvel]
    exact (hR (γ t)).1
  have hFun : (fun t=>Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))) = fun _=>1 :=
    funext hOne
  unfold nativeTrajectoryContactAction
  rw [hFun,intervalIntegral.integral_const]
  simp

def nativePositivePeriodSpectrum (R : SmoothVectorField E M) : Set ℝ :=
  {T | 0<T ∧ ∃ γ : ℝ→M, IsMIntegralCurve (I:=IE) γ R.atPoint ∧ Function.Periodic γ T}

def nativePositiveContactActionSpectrum (α : Form E M 1) (R : SmoothVectorField E M) : Set ℝ :=
  {A | ∃ (γ : ℝ→M) (T : ℝ), 0<T ∧ IsMIntegralCurve (I:=IE) γ R.atPoint ∧
       Function.Periodic γ T ∧ nativeTrajectoryContactAction α γ T=A}

/-- Equality of literal action and period sets, including all multiple
covers, rather than a definition which identifies them by assumption. -/
theorem actual_native_reeb_action_spectrum_eq_periods
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) :
    nativePositiveContactActionSpectrum α R=nativePositivePeriodSpectrum R := by
  ext A
  constructor
  · rintro ⟨γ,T,hT,hγ,hPer,h⟩
    rw [actual_native_reeb_segment_action_eq_elapsed α R hR γ hγ] at h
    subst A
    exact ⟨hT,γ,hγ,hPer⟩
  · rintro ⟨hA,γ,hγ,hPer⟩
    exact ⟨γ,A,hA,hγ,hPer,actual_native_reeb_segment_action_eq_elapsed α R hR γ hγ A⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- The real positive period set is closed and separated from zero.
The original complete flow is constructed from the compact manifold;
proper projection transfers a closed genuine return-time set. -/
theorem actual_native_reeb_period_spectrum_closed_and_gap
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) :
    ∃ δ>0, IsClosed (nativePositivePeriodSpectrum R) ∧
      nativePositivePeriodSpectrum R⊆Ici δ := by
  have hK : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure
      (subset_univ _)
  obtain ⟨P,_⟩ := actual_native_smooth_compactly_supported_complete_flow R hK
  obtain ⟨δ,hδ,hGap⟩ := actual_hofer_native_reeb_periods_have_positive_uniform_lower_bound α R hR
  let S : Set (M×ℝ) := (Prod.snd ⁻¹' Ici δ) ∩ {q | P.eval q=q.1}
  have hS : IsClosed S := (isClosed_Ici.preimage continuous_snd).inter
    (isClosed_eq P.joint continuous_fst)
  have hEq : nativePositivePeriodSpectrum R=Prod.snd '' S := by
    ext t
    constructor
    · rintro ⟨ht,γ,hγ,hPer⟩
      have hAgree : (fun s=>P.eval (γ 0,s))=γ :=
        isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀:=0)
          (native_field_contMDiff_one R) (P.derivative (γ 0)) hγ (P.zero (γ 0))
      have hRet : P.eval (γ 0,t)=γ 0 := (congrFun hAgree t).trans
        (by simpa only [zero_add] using hPer 0)
      exact ⟨(γ 0,t),⟨hGap γ hγ t ht hPer,hRet⟩,rfl⟩
    · rintro ⟨⟨p,t⟩,hp,rfl⟩
      change δ≤t ∧ P.eval (p,t)=p at hp
      refine ⟨hδ.trans_le hp.1,(fun s=>P.eval (p,s)),P.derivative p,?_⟩
      intro s
      change P.eval (p,s+t)=P.eval (p,s)
      rw [P.time_add,hp.2]
  refine ⟨δ,hδ,?_⟩
  constructor
  · rw [hEq]
    exact isClosedMap_snd_of_compactSpace S hS
  · rintro t ⟨ht,γ,hγ,hPer⟩
    exact hGap γ hγ t ht hPer

/-- Every upper-truncated actual positive action spectrum is compact;
an empty spectrum is allowed. -/
theorem actual_native_reeb_action_spectrum_bounded_section_compact
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (B : ℝ) : IsCompact (nativePositiveContactActionSpectrum α R ∩ Iic B) := by
  rw [actual_native_reeb_action_spectrum_eq_periods α R hR]
  obtain ⟨δ,_,hC,hG⟩ := actual_native_reeb_period_spectrum_closed_and_gap α R hR
  exact (isCompact_Icc : IsCompact (Icc δ B)).of_isClosed_subset
    (hC.inter isClosed_Iic) (fun _ hz=>⟨hG hz.1,hz.2⟩)

/-- Genuine least strictly positive action attained by an original
closed Reeb trajectory, IF any such trajectory exists. -/
theorem actual_native_reeb_action_spectrum_attains_least_if_nonempty
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (hN : (nativePositiveContactActionSpectrum α R).Nonempty) :
    ∃ A>0, IsLeast (nativePositiveContactActionSpectrum α R) A := by
  obtain ⟨B,hB⟩ := hN
  have hC := actual_native_reeb_action_spectrum_bounded_section_compact α R hR B
  obtain ⟨A,hA⟩ := hC.exists_isLeast ⟨B,⟨hB,mem_Iic.mpr le_rfl⟩⟩
  have hp : 0<A := by
    have hMem := hA.1.1
    rw [actual_native_reeb_action_spectrum_eq_periods α R hR] at hMem
    exact hMem.1
  refine ⟨A,hp,hA.1.1,?_⟩
  intro t ht
  by_cases h : t≤B
  · exact hA.2 ⟨ht,mem_Iic.mpr h⟩
  · exact (mem_Iic.mp hA.1.2).trans (le_of_lt (lt_of_not_ge h))

#print axioms actual_native_reeb_segment_action_eq_elapsed
#print axioms actual_native_reeb_action_spectrum_eq_periods
#print axioms actual_native_reeb_period_spectrum_closed_and_gap
#print axioms actual_native_reeb_action_spectrum_bounded_section_compact
#print axioms actual_native_reeb_action_spectrum_attains_least_if_nonempty
end CannasHarness.Smooth.Ch11HoferActionSpectrum
