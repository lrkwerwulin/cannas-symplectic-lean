import CannasHarness.Chapter30ActualTransverseProperCutoff
import CannasHarness.Chapter27ActualHW21MetricTangentNaturality
import CannasHarness.Chapter28ActualStockAmbientHaarAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The original torus-average of a moving native tangent section:
differentiate the actual original action on actual tangent fibers, then
integrate against normalized Haar, with no supplied invariant metric. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Filter Topology Manifold Bundle MeasureTheory Metric
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch27HW21InvariantMetric CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {E M K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype K]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle IE M
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,D)
local notation "IP" => ModelWithCorners.prod IE IT
local notation "Haar" => actualStockAmbientProbabilityHaar K
local instance actualTubeStockCharts : ChartedSpace D T := standardCircleProductChartedSpace K
local instance actualTubeStockLieGroup : LieGroup IT ∞ T := standardCircleProductLieGroup K
local instance actualTubeStockMeasurable : MeasurableSpace T := borel T
local instance actualTubeStockBorel : BorelSpace T := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The exact true ambient parameter integral localized to the base
variable's actual chart and an arbitrary prescribed open domain. -/
theorem actual_tube_haar_average_smooth_on {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (U : Set M) (hU : IsOpen U) (A : M×T→F)
    (hA : ContMDiffOn IP 𝓘(ℝ,F) ∞ A (U ×ˢ (univ : Set T))) :
    ContMDiffOn IE 𝓘(ℝ,F) ∞ (fun p=>∫ g : T,A (p,g) ∂Haar) U := by
  intro p hp
  let c := extChartAt IE p
  let W := c.target ∩ c.symm ⁻¹' U
  let a : E×T→F := fun q=>A (c.symm q.1,q.2)
  have hW : IsOpen W := ((contMDiffOn_extChartAt_symm (I:=IE) (n:=∞) p).continuousOn).isOpen_inter_preimage (isOpen_extChartAt_target p) hU
  have hFirst : ContMDiffOn IP IE ∞ (fun q : E×T=>c.symm q.1) (W ×ˢ (univ : Set T)) :=
    (contMDiffOn_extChartAt_symm (I:=IE) p).comp contMDiffOn_fst (fun _ h=>h.1.1)
  have ha : ContMDiffOn IP 𝓘(ℝ,F) ∞ a (W ×ˢ (univ : Set T)) :=
    hA.comp (hFirst.prodMk contMDiffOn_snd) (fun _ h=>⟨h.1.2,h.2⟩)
  have hm : ContDiffOn ℝ ∞ (fun y : E=>∫ g : T,a (y,g) ∂Haar) W :=
    actualStockAmbientAverage_contDiffOn Haar a hW ha
  have hs : p∈c.source := mem_extChartAt_source p
  have ht : c p∈W := ⟨c.map_source hs,by change c.symm (c p)∈U; rw [c.left_inv hs]; exact hp⟩
  have hD := (hm (c p) ht).contDiffAt (hW.mem_nhds ht)
  have hC : ContMDiffAt IE IE ∞ c p := contMDiffAt_extChartAt
  apply ((hD.contMDiffAt.comp p hC).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hs] with q hq
  change (∫ g : T,A (q,g) ∂Haar) = ∫ g : T,A (c.symm (c q),g) ∂Haar
  rw [c.left_inv hq]

def actualTubeActionDerivative (ψ : SmoothAction D T E M) (g : T) (p : M) : E→L[ℝ]E :=
  mfderiv IE IE (ψ.action g) p

/-- Pullback of a moving vector to the original tangent fiber at p. -/
def actualTubePullVector (ψ : SmoothAction D T E M) (V : SmoothVectorField E M) (p : M) (g : T) : E :=
  actualTubeActionDerivative ψ g⁻¹ (ψ.action g p) (V.atPoint (ψ.action g p))

omit [FiniteDimensional ℝ E] in
theorem actual_tube_pull_vector_total_smooth (ψ : SmoothAction D T E M)
    (V : SmoothVectorField E M) :
    ContMDiff IP (IE).tangent ∞ (fun q : M×T=>(⟨q.1,actualTubePullVector (E:=E) ψ V q.1 q.2⟩:TB)) := by
  have hi : ContMDiff IP IT ∞ (fun q : M×T=>q.2⁻¹) := contMDiff_snd.inv
  have hV := V.smooth.comp (hw21BaseAction_smooth ψ)
  have h := (hw21TangentAction_smooth ψ).comp (hV.prodMk hi)
  convert h using 1
  funext q
  let u := (⟨ψ.action q.2 q.1,V.atPoint (ψ.action q.2 q.1)⟩:TB)
  change (⟨q.1,actualTubePullVector (E:=E) ψ V q.1 q.2⟩:TB)=hw21TangentAction ψ (u,q.2⁻¹)
  have hq : ψ.action q.2⁻¹ (ψ.action q.2 q.1)=q.1 := by
    rw [← ψ.mul,inv_mul_cancel,ψ.one]
  have h1 := congrArg
    (fun p : M=>(⟨p,show TangentSpace IE p from actualTubePullVector (E:=E) ψ V q.1 q.2⟩:TB)) hq.symm
  exact h1.trans (hw21TangentAction_eq ψ u q.2⁻¹).symm

omit [FiniteDimensional ℝ E] in
theorem actual_tube_pull_vector_continuous (ψ : SmoothAction D T E M)
    (V : SmoothVectorField E M) (p : M) :
    Continuous (actualTubePullVector ψ V p) := by
  let e := trivializationAt E (TangentSpace IE) p
  have hp : p∈e.baseSet := mem_baseSet_trivializationAt E (TangentSpace IE) p
  let a (g : T) := (⟨p,actualTubePullVector (E:=E) ψ V p g⟩:TB)
  have ha : Continuous a :=
    (actual_tube_pull_vector_total_smooth ψ V).continuous.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun g=>(e (a g)).2) := continuous_snd.comp
    (e.continuousOn.comp_continuous ha (fun _=>e.mem_source.mpr hp))
  refine ((e.symmL ℝ p).continuous.comp he).congr ?_
  intro g
  change e.symmL ℝ p ((e (a g)).2)=actualTubePullVector ψ V p g
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp,e.symmL_continuousLinearMapAt (R:=ℝ) hp]

omit [FiniteDimensional ℝ E] in
theorem actual_tube_pull_vector_integrable (ψ : SmoothAction D T E M)
    (V : SmoothVectorField E M) (p : M) :
    Integrable (actualTubePullVector ψ V p) Haar :=
  (actual_tube_pull_vector_continuous ψ V p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def actualTubeHaarVector (ψ : SmoothAction D T E M) (V : SmoothVectorField E M) (p : M) : E :=
  ∫ g : T,actualTubePullVector ψ V p g ∂Haar

/-- Integrating in one actual moving tangent trivialization commutes
with the necessary linear map out of the true original fiber. -/
theorem actual_tube_haar_vector_smooth (ψ : SmoothAction D T E M) (V : SmoothVectorField E M) :
    ContMDiff IE (IE).tangent ∞ (fun p=>(⟨p,actualTubeHaarVector (E:=E) ψ V p⟩:TB)) := by
  intro p
  let e := trivializationAt E (TangentSpace IE) p
  have hp : p∈e.baseSet := mem_baseSet_trivializationAt E (TangentSpace IE) p
  let a (q : M×T) := (⟨q.1,actualTubePullVector (E:=E) ψ V q.1 q.2⟩:TB)
  let C (q : M×T) := (e (a q)).2
  have hC : ContMDiffOn IP IE ∞ C (e.baseSet ×ˢ (univ:Set T)) := by
    apply ((e.contMDiffOn_iff (IM:=IP) (n:=∞) (f:=a) ?_).mp
      (actual_tube_pull_vector_total_smooth ψ V).contMDiffOn).2
    intro q hq
    exact e.mem_source.mpr hq.1
  have hM := actual_tube_haar_average_smooth_on e.baseSet e.open_baseSet C hC
  apply (e.contMDiffAt_section_iff (IB:=IE) (n:=∞) hp).mpr
  apply ((hM p hp).contMDiffAt (e.open_baseSet.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with x hx
  let A : E→L[ℝ]E := by
    change TangentSpace IE x→L[ℝ]E
    exact e.continuousLinearMapAt ℝ x
  let I : E := actualTubeHaarVector ψ V x
  change (e (⟨x,I⟩:TB)).2 = ∫ g:T,C (x,g) ∂Haar
  calc
    _ = A I := (e.continuousLinearMapAt_apply_of_mem ℝ hx I).symm
    _ = ∫ g:T,A (actualTubePullVector ψ V x g) ∂Haar :=
      (A.integral_comp_comm (actual_tube_pull_vector_integrable ψ V x)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall
      (fun g=>e.continuousLinearMapAt_apply_of_mem ℝ hx (actualTubePullVector (E:=E) ψ V x g)))

def actualTubeHaarField (ψ : SmoothAction D T E M) (V : SmoothVectorField E M) : SmoothVectorField E M :=
  ⟨actualTubeHaarVector ψ V,actual_tube_haar_vector_smooth ψ V⟩

theorem actual_tube_haar_field_equivariant (ψ : SmoothAction D T E M) (V : SmoothVectorField E M)
    (h : T) (p : M) :
    actualTubeActionDerivative ψ h p ((actualTubeHaarField ψ V).atPoint p)=
      (actualTubeHaarField ψ V).atPoint (ψ.action h p) := by
  let A := actualTubePullVector ψ V
  have he (g : T) : A (ψ.action h p) g=actualTubeActionDerivative ψ h p (A p (h*g)) := by
    rw [mul_comm h g]
    let u : E := V.atPoint (ψ.action g (ψ.action h p))
    unfold A actualTubePullVector
    rw [ψ.mul g h]
    have hC := hw21ActionDerivative_mul ψ h (g*h)⁻¹ (ψ.action g (ψ.action h p)) u
    have hG : h*(g*h)⁻¹=g⁻¹ := by simp [mul_inv_rev,← mul_assoc]
    have hP : ψ.action (g*h)⁻¹ (ψ.action g (ψ.action h p))=p := by
      rw [← ψ.mul g h,← ψ.mul,inv_mul_cancel,ψ.one]
    rw [hG,hP] at hC
    exact hC
  change actualTubeActionDerivative ψ h p (∫ g:T,A p g ∂Haar)=∫ g:T,A (ψ.action h p) g ∂Haar
  let H := actualTubeActionDerivative ψ h p
  calc
    _ = ∫ g:T,H (A p g) ∂Haar :=
      (H.integral_comp_comm (actual_tube_pull_vector_integrable ψ V p)).symm
    _ = ∫ g:T,H (A p (h*g)) ∂Haar :=
      (actualStockAmbientHaar_integral_mul_left (fun g:T=>H (A p g)) h).symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fun g=>(he g).symm))

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem actual_tube_scalar_derivative_invariant (ψ : SmoothAction D T E M)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f) (hInv : ∀ g x, f (ψ.action g x)=f x)
    (g : T) (x : M) (v : E) :
    actualTubeScalarDerivative (E:=E) f (ψ.action g x) (actualTubeActionDerivative ψ g x v)=
      actualTubeScalarDerivative (E:=E) f x v := by
  have he : f ∘ψ.action g=f := funext (hInv g)
  have h := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((hw21ActionElement_smooth ψ g).mdifferentiableAt (by simp))
  rw [he] at h
  exact (DFunLike.congr_fun h v).symm

theorem actual_tube_haar_preserves_compact_normalizer (ψ : SmoothAction D T E M)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f) (hInv : ∀ g x, f (ψ.action g x)=f x)
    (χ : ℝ→ℝ) (r : ℝ) (V : SmoothVectorField E M)
    (hV : ∀ x,actualTubeScalarDerivative (E:=E) f x (V.atPoint x)=χ (f x))
    (hK : ∀ x, f x∉Metric.closedBall (0:ℝ) r→V.atPoint x=0) :
    (∀ x,actualTubeScalarDerivative (E:=E) f x ((actualTubeHaarField ψ V).atPoint x)=χ (f x)) ∧
    (∀ x, f x∉Metric.closedBall (0:ℝ) r→(actualTubeHaarField ψ V).atPoint x=0) := by
  constructor
  · intro x
    change actualTubeScalarDerivative (E:=E) f x (∫g:T,actualTubePullVector ψ V x g ∂Haar)=_
    rw [← (actualTubeScalarDerivative (E:=E) f x).integral_comp_comm
      (actual_tube_pull_vector_integrable ψ V x),← show (∫ _ : T,χ (f x) ∂Haar)=χ (f x) by
        simp [integral_const,measureReal_def]]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    have hP : ψ.action g⁻¹ (ψ.action g x)=x := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
    have h := actual_tube_scalar_derivative_invariant ψ f hf hInv g⁻¹ (ψ.action g x)
      (V.atPoint (ψ.action g x))
    rw [hP,hV,hInv] at h
    exact h
  · intro x hx
    change (∫g:T,actualTubePullVector ψ V x g ∂Haar)=0
    have he (g : T) : actualTubePullVector ψ V x g=0 := by
      have h : f (ψ.action g x)∉Metric.closedBall (0:ℝ) r := by rwa [hInv]
      rw [actualTubePullVector,hK _ h,map_zero]
    simp [he]

#print axioms actual_tube_haar_average_smooth_on
#print axioms actual_tube_pull_vector_total_smooth
#print axioms actual_tube_pull_vector_integrable
#print axioms actual_tube_haar_vector_smooth
#print axioms actual_tube_haar_field_equivariant
#print axioms actual_tube_scalar_derivative_invariant
#print axioms actual_tube_haar_preserves_compact_normalizer
end CannasHarness.Smooth.Ch30ActualTransverseTube
