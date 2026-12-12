import CannasHarness.Chapter28RelativeCornerIntervalIntegral
import CannasHarness.Chapter28RelativeCornerSymplecticShear
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval BigOperators
namespace CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28RelativeCornerIntervalIntegral

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)

def cornerCovector : V→L[ℝ](V→L[ℝ]ℝ) :=
  ∑ i : ι,(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℝ) i).smulRight
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι↦ℝ) i)

theorem cornerCovector_apply (a v : V) : cornerCovector a v=cornerDot a v := by
  simp only [cornerCovector,cornerDot,sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul]
  rfl

theorem cornerDot_comm (a v : V) : cornerDot a v=cornerDot v a :=
  Finset.sum_congr rfl fun _ _↦mul_comm _ _

/-- Actual straight segment with freely varying endpoint and time. -/
def cornerRadialPoint (c : V) (p : V×ℝ) : V := c+p.2•(p.1-c)

omit [Fintype ι] in
theorem cornerRadialPoint_mem (S : Set V) (hS : Convex ℝ S) (c x : V) (hc : c∈S) (hx : x∈S)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    cornerRadialPoint c (x,t)∈S := hS.add_smul_sub_mem hc hx ht

omit [Fintype ι] in
theorem cornerRadialPoint_zero (c x : V) : cornerRadialPoint c (x,0)=c := by
  simp [cornerRadialPoint]

omit [Fintype ι] in
theorem cornerRadialPoint_one (c x : V) : cornerRadialPoint c (x,1)=x := by
  rw [cornerRadialPoint]
  change c+(1:ℝ)•(x-c)=x
  rw [one_smul,add_sub_cancel]

theorem cornerRadialPoint_contDiff (c : V) : ContDiff ℝ ∞ (cornerRadialPoint c) :=
  contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

theorem cornerRadialPoint_hasFDerivAt_spatial (c x : V) (t : ℝ) :
    HasFDerivAt (fun y ↦ cornerRadialPoint c (y,t)) (t • (1:V→L[ℝ]V)) x := by
  exact ((((ContinuousLinearMap.id ℝ V).hasFDerivAt).sub_const c).const_smul t).const_add c

theorem cornerRadialPoint_hasDerivAt_time (c x : V) (t : ℝ) :
    HasDerivAt (fun t' ↦ cornerRadialPoint c (x,t')) (x-c) t := by
  have h := ((hasDerivAt_id t).smul_const (x-c)).const_add c
  change HasDerivAt (fun t' : ℝ ↦ c+t'•(x-c)) (x-c) t
  simpa only [id_eq,one_smul] using h

/-- Actual integrand defining the relative scalar generating function. -/
def cornerRadialIntegrand (τ : V→V) (c : V) (p : V×ℝ) : ℝ :=
  cornerCovector (τ (cornerRadialPoint c p)) (p.1-c)

def cornerRadialPotential (τ : V→V) (c x : V) : ℝ :=
  ∫t : ℝ in 0..1,cornerRadialIntegrand τ c (x,t)

/-- The spatial derivative is extracted from the actual joint
integrand, with unchanged real parameter t. -/
def cornerRadialIntegrandSpatialD (τ : V→V) (c : V) (p : V×ℝ) : V→L[ℝ]ℝ :=
  (fderiv ℝ (cornerRadialIntegrand τ c) p).comp (ContinuousLinearMap.inl ℝ V ℝ)

theorem cornerRadialIntegrand_continuousOn_relative (τ : V→V) (D : Set V) (hD : Convex ℝ D)
    (hτ : ContinuousOn τ D) (c : V) (hc : c∈D) :
    ContinuousOn (cornerRadialIntegrand τ c) (D×ˢIcc (0:ℝ) 1) := by
  have hM : MapsTo (cornerRadialPoint c) (D×ˢIcc (0:ℝ) 1) D :=
    fun (p : V×ℝ) hp↦cornerRadialPoint_mem D hD c p.1 hc hp.1 p.2 hp.2
  have hR := hτ.comp (cornerRadialPoint_contDiff c).continuous.continuousOn hM
  exact (cornerCovector.continuous.comp_continuousOn hR).clm_apply
    (continuous_fst.sub continuous_const).continuousOn

theorem cornerRadialPotential_continuousOn (τ : V→V) (D : Set V) (hD : Convex ℝ D)
    (hτ : ContinuousOn τ D) (c : V) (hc : c∈D) :
    ContinuousOn (cornerRadialPotential τ c) D :=
  relativeUnitAverage_continuousOn (cornerRadialIntegrand τ c) D
    (cornerRadialIntegrand_continuousOn_relative τ D hD hτ c hc)

theorem cornerRadialIntegrand_smoothOn_tube (τ : V→V) (S : Set V) (hτ : ContDiffOn ℝ ∞ τ S) (c : V) :
    ContDiffOn ℝ ∞ (cornerRadialIntegrand τ c) ((cornerRadialPoint c) ⁻¹' S) := by
  have h0 := hτ.comp (cornerRadialPoint_contDiff c).contDiffOn (fun _ h↦h)
  exact (cornerCovector.contDiff.comp_contDiffOn h0).clm_apply
    (contDiff_fst.sub contDiff_const).contDiffOn

theorem cornerRadialIntegrandSpatialD_continuousOn (τ : V→V) (S : Set V)
    (hS : IsOpen S) (hCv : Convex ℝ S) (hτ : ContDiffOn ℝ ∞ τ S) (c : V) (hc : c∈S) :
    ContinuousOn (cornerRadialIntegrandSpatialD τ c) (S×ˢIcc (0:ℝ) 1) := by
  have hO := hS.preimage (cornerRadialPoint_contDiff c).continuous
  have hC : ContDiffOn ℝ ∞ (fderiv ℝ (cornerRadialIntegrand τ c)) ((cornerRadialPoint c) ⁻¹' S) :=
    (cornerRadialIntegrand_smoothOn_tube τ S hτ c).fderiv_of_isOpen hO (by simp)
  have hD : ContinuousOn (fderiv ℝ (cornerRadialIntegrand τ c)) (S×ˢIcc (0:ℝ) 1) :=
    hC.continuousOn.mono (fun p hp↦cornerRadialPoint_mem S hCv c p.1 hc hp.1 p.2 hp.2)
  exact hD.clm_comp continuousOn_const

theorem cornerRadialIntegrand_hasFDerivAt_spatial (τ : V→V) (S : Set V) (hS : IsOpen S)
    (hCv : Convex ℝ S) (hτ : ContDiffOn ℝ ∞ τ S) (c x : V) (hc : c∈S) (hx : x∈S)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    HasFDerivAt (fun y↦cornerRadialIntegrand τ c (y,t)) (cornerRadialIntegrandSpatialD τ c (x,t)) x := by
  have hO := hS.preimage (cornerRadialPoint_contDiff c).continuous
  have hm : (x,t)∈(cornerRadialPoint c)⁻¹' S := cornerRadialPoint_mem S hCv c x hc hx t ht
  have hD := (((cornerRadialIntegrand_smoothOn_tube τ S hτ c).contDiffAt
    (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have h0 : HasFDerivAt (fun _ : V↦t) (0:V→L[ℝ]ℝ) x := hasFDerivAt_const t x
  exact hD.comp x ((ContinuousLinearMap.id ℝ V).hasFDerivAt.prodMk h0)
end CannasHarness.Chapter28CornerNativeRadialData
