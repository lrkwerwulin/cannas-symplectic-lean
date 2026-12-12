import CannasHarness.Chapter07ActualFamilySpacetimeKernel
import CannasHarness.Chapter07ActualOriginalMoserIsotopy
import CannasHarness.Chapter07ActualOriginalMoserData
import CannasHarness.Chapter30ActualNativeNullHomotopyTransport

/-! Literal Cannas Theorem 7.3. The auxiliary compact-time homotopy
evaluates the *original complete flow* at an arbitrary prescribed
original time t. Its reparameterization as a test path is not a
reparameterization of the resulting isotopy or of the original family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualOriginalMoserTheorem
open Ch07ActualFamilySpacetimeForm Ch07ActualFamilySpacetimeKernel
open Ch07ActualOriginalMoserData Ch07ActualOriginalMoserIsotopy
open Ch07ActualManifoldTimeDerivative Ch07ActualNativeExactTimeExtension
open Ch07ActualRelativeMoserField Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IU" => ModelWithCorners.prod IF IR
local notation "N" => (M×ℝ)
local notation "D₀" => (E×ℝ)
local instance (priority:=10) transportProductChart : ChartedSpace (E×ℝ) N :=
  prodChartedSpace E M ℝ ℝ
local instance transportProductManifoldProd : IsManifold IP ∞ N := inferInstance
local instance transportProductManifold : IsManifold IF ∞ N := by
  have h : IsManifold IP ∞ N := transportProductManifoldProd
  rw [modelWithCornersSelf_prod]
  exact h

def originalMoserTraceParameter (t : ℝ) (r : ℝ) : ℝ := t*Real.smoothTransition r

theorem original_moser_trace_parameter_smooth (t : ℝ) :
    ContDiff ℝ ∞ (originalMoserTraceParameter t) :=
  contDiff_const.mul Real.smoothTransition.contDiff

theorem original_moser_trace_parameter_in_original {t : ℝ} (ht : t∈timeInterval) (r : ℝ) :
    originalMoserTraceParameter t r∈timeInterval :=
  ⟨mul_nonneg ht.1 (Real.smoothTransition.nonneg r),
    (mul_le_of_le_one_right ht.1 (Real.smoothTransition.le_one r)).trans ht.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
def originalMoserTrace {w : ℝ→Form E M 2} {η : ℝ→Form E M 1}
    (C : ActualOriginalMoserFlowData w η) (t : ℝ) (q : N×ℝ) : N :=
  C.flow.eval ((q.1.1,0),originalMoserTraceParameter t q.2)

omit [FiniteDimensional ℝ E] in
theorem original_moser_trace_smooth {w : ℝ→Form E M 2} {η : ℝ→Form E M 1}
    (C : ActualOriginalMoserFlowData w η) (t : ℝ) :
    ContMDiff IU IF ∞ (originalMoserTrace C t) := by
  let J : N→N := fun p=>(p.1,0)
  have hJ : ContMDiff IF IF ∞ J :=
    (native_family_spacetime_slice_smooth (E:=E) (M:=M) 0).comp native_family_spacetime_pr_smooth
  have hτ : ContMDiff IR IR ∞ (originalMoserTraceParameter t) :=
    (original_moser_trace_parameter_smooth t).contMDiff
  exact C.flow_smooth.comp ((hJ.comp contMDiff_fst).prodMk (hτ.comp contMDiff_snd))

omit [FiniteDimensional ℝ E] in
/-- True native time derivative of the auxiliary path, literally a
scalar multiple of the true suspension vector at its original point. -/
theorem original_moser_trace_vertical_jet {w : ℝ→Form E M 2} {η : ℝ→Form E M 1}
    (C : ActualOriginalMoserFlowData w η) (t : ℝ) (p : N) (r : ℝ) :
    (show D₀ from mfderiv IU IF (originalMoserTrace C t) (p,r) (0,1)) =
      deriv (originalMoserTraceParameter t) r •
        (show D₀ from C.field.atPoint (originalMoserTrace C t (p,r))) := by
  let H := originalMoserTrace C t
  let τ := originalMoserTraceParameter t
  let q := H (p,r)
  let j : ℝ→N×ℝ := fun s=>(p,s)
  let J := ContinuousLinearMap.inr ℝ D₀ ℝ
  let L : (D₀×ℝ)→L[ℝ]D₀ := mfderiv IU IF H (p,r)
  have hj : HasMFDerivAt IR IU j r J :=
    (hasMFDerivAt_const (I:=IR) (I':=IF) p r).prodMk (hasMFDerivAt_id (I:=IR) r)
  have hH : HasMFDerivAt IU IF H (p,r) L :=
    ((original_moser_trace_smooth C t).mdifferentiableAt (by simp)).hasMFDerivAt
  have hFrom : HasMFDerivAt IR IF (fun s=>C.flow.eval ((p.1,0),τ s)) r (L.comp J) := hH.comp r hj
  have hτ : HasDerivAt τ (deriv τ r) r :=
    ((original_moser_trace_parameter_smooth t).differentiable (by simp) r).hasDerivAt
  have hτ' : HasMFDerivAt IR IR τ r ((1:ℝ→L[ℝ]ℝ).smulRight (deriv τ r)) :=
    hτ.hasFDerivAt.hasMFDerivAt
  have hTo := (C.flow.derivative (p.1,0) (τ r)).comp r hτ'
  have hMap := hFrom.mfderiv.symm.trans hTo.mfderiv
  have h := congrArg (fun T : ℝ→L[ℝ]D₀=>T 1) hMap
  change L (0,1)=(1*deriv τ r) • (show D₀ from C.field.atPoint q) at h
  rwa [one_mul] at h

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
theorem actual_original_moser_flow_native_pullback
    (w : ℝ→Form E M 2) (hS : ∀t∈timeInterval,(w t).IsSymplectic)
    (A : ActualOriginalMoserData w) (C : ActualOriginalMoserFlowData w A.forcing)
    (a : ℝ→Form E M 1) (ha : Form.IsSmoothFamily a univ)
    (hEq : EqOn a A.primitive timeInterval)
    (t : ℝ) (ht : t∈timeInterval) :
    (w t).pullback (C.isotopy.atTime t)=w 0 := by
  let θ := nativeFamilyMoserSpacetime (w 0) a
  let H := originalMoserTrace C t
  have h0 : (0:ℝ)∈timeInterval := by norm_num [timeInterval]
  have hθ := native_family_moser_spacetime_smooth_closed (w 0) (hS 0 h0).1 (hS 0 h0).2.1 a ha
  have hH : ContMDiff IU IF ∞ H := original_moser_trace_smooth C t
  have hExact (s : ℝ) (hs : s∈timeInterval) : (w s-w 0).IsExteriorDerivative (a s) := by
    rw [hEq hs]
    exact A.primitive_exact s hs
  have hNull (p : N) (r : ℝ) (v : D₀) :
      Form.eval₂ θ (H (p,r)) ((show (D₀×ℝ)→L[ℝ]D₀ from mfderiv IU IF H (p,r)) (0,1)) v=0 := by
    let y := H (p,r)
    let s := originalMoserTraceParameter t r
    have hs : s∈timeInterval := original_moser_trace_parameter_in_original ht r
    have hy : y.2=s := C.original_clock p.1 s hs
    have hyT : y.2∈timeInterval := hy.symm ▸ hs
    have hη : manifoldTimeDerivative univ a y.2=A.forcing y.2 :=
      (native_family_same_time_derivative A.primitive a ha hEq y.2 hyT).trans
        (congrFun A.forcing_is_time_derivative y.2).symm
    have hX (u : E) : Form.eval₂ (w y.2) y.1 (relativeMoserField w A.forcing y.2 y.1) u=
        -Form.eval₁ (manifoldTimeDerivative univ a y.2) y.1 u := by
      rw [hη]
      exact (relativeMoserField_contraction_and_unique w A.forcing y.2 y.1 (hS y.2 hyT).2.2).1 u
    have hV : Form.eval₂ θ y (C.field.atPoint y) v=0 := by
      have hh := C.original_field y hyT
      change θ y ![(show D₀ from C.field.atPoint y),v]=0
      rw [hh]
      exact native_family_moser_spacetime_null (w 0) (w y.2) a ha y (hExact _ hyT) _ hX v
    let L : (D₀×ℝ)→L[ℝ]D₀ := mfderiv IU IF H (p,r)
    let Y : D₀ := C.field.atPoint y
    let B : D₀ [⋀^Fin 2]→L[ℝ]ℝ := θ y
    have hJet : L (0,1)=deriv (originalMoserTraceParameter t) r • Y :=
      original_moser_trace_vertical_jet C t p r
    have hBk : B ![Y,v]=0 := hV
    change B ![L (0,1),v]=0
    rw [hJet,←nativePairContraction_eval,map_smul,smul_apply,nativePairContraction_eval,hBk,smul_zero]
  have hTransport := actual_native_closed_two_form_null_homotopy_transport H hH θ hθ.1 hθ.2 hNull
  let j (s : ℝ) : M→N := fun p=>(p,s)
  let Q (r : ℝ) : N→N := fun p=>H (p,r)
  let ρ : M ≃ₘ⟮IE,IE⟯ M := C.isotopy.atTime t
  have hj (s : ℝ) : ContMDiff IE IF ∞ (j s) := native_family_spacetime_slice_smooth s
  have hQ (r : ℝ) : ContMDiff IF IF ∞ (Q r) := hH.comp (contMDiff_id.prodMk contMDiff_const)
  have hJ₀ : Q 0 ∘ j 0=j 0 := by
    funext p
    change C.flow.eval ((p,0),t*Real.smoothTransition 0)=(p,0)
    rw [Real.smoothTransition.zero,mul_zero,C.flow.zero]
  have hJ₁ : Q 1 ∘ j 0=j t ∘ ρ := by
    funext p
    change C.flow.eval ((p,0),t*Real.smoothTransition 1)=(ρ p,t)
    rw [Real.smoothTransition.one,mul_one]
    exact C.original_slice p ht
  have hEnd := congrArg (fun B : Form D₀ N 2=>(Form.pullback (j 0) B : Form E M 2)) hTransport
  change (Form.pullback (j 0) (Form.pullback (Q 1) θ : Form D₀ N 2) : Form E M 2)=
    Form.pullback (j 0) (Form.pullback (Q 0) θ : Form D₀ N 2) at hEnd
  rw [←actual_native_form_pullback_comp (j 0) (Q 1) (hj 0) (hQ 1),
      ←actual_native_form_pullback_comp (j 0) (Q 0) (hj 0) (hQ 0),hJ₁,hJ₀,
      actual_native_form_pullback_comp ρ (j t) ρ.contMDiff (hj t) θ] at hEnd
  have hSlice (s : ℝ) (hs : s∈timeInterval) : (Form.pullback (j s) θ : Form E M 2)=w s :=
    native_family_moser_spacetime_slice (w 0) (w s) a ha s (hExact s hs)
  rw [hSlice t ht,hSlice 0 h0] at hEnd
  exact hEnd

/-- The actual general-family Moser theorem, on the original
compact Hausdorff manifold and with transport at EVERY original time. -/
theorem actual_original_moser_family_transport (w : ℝ→Form E M 2)
    (hw : Form.IsSmoothFamily w timeInterval)
    (h : ∀t∈timeInterval,(w t).IsSymplectic∧Form.Cohomologous (k:=1) (w t) (w 0)) :
    ∃ ρ : Isotopy E M,∀ t∈timeInterval,(w t).pullback (ρ.atTime t)=w 0 := by
  obtain ⟨A⟩ := exists_actual_original_moser_data w hw h
  obtain ⟨C⟩ := exists_actual_original_moser_complete_flow_data w A.forcing hw A.forcing_smooth
    (fun t ht=>(h t ht).1.2.2)
  obtain ⟨a,ha,hEq⟩ := exists_actual_native_exact_time_extension A.primitive A.primitive_smooth
  exact ⟨C.isotopy,fun t ht=>actual_original_moser_flow_native_pullback w (fun s hs=>(h s hs).1)
    A C a ha hEq t ht⟩

/-- Exact original Cannas 7.3 statement, with the book's native
smooth compact Hausdorff manifold setting. -/
theorem cannas_theorem_7_3_actual (w₀ w₁ : SymplecticForm E M) : moserFamilyStatement w₀ w₁ := by
  intro w h₀ _h₁ hw h
  have h' (t : ℝ) (ht : t∈timeInterval) :
      (w t).IsSymplectic∧Form.Cohomologous (k:=1) (w t) (w 0) := by
    rw [h₀]
    exact h t ht
  obtain ⟨ρ,hρ⟩ := actual_original_moser_family_transport w hw h'
  exact ⟨ρ,fun t ht=>(hρ t ht).trans h₀⟩

#print axioms original_moser_trace_smooth
#print axioms original_moser_trace_vertical_jet
#print axioms actual_original_moser_flow_native_pullback
#print axioms actual_original_moser_family_transport
#print axioms cannas_theorem_7_3_actual
end CannasHarness.Smooth.Ch07ActualOriginalMoserTheorem

