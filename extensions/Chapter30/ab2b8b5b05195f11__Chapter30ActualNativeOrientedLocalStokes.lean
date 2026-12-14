import CannasHarness.Chapter30ActualNativeOrientedChartIntegral
import CannasHarness.Chapter30ActualCompactOpenChartStokes
import CannasHarness.Chapter16LocalExteriorCalculus

/-! A genuine signed manifold integral of a derivative whose original
support is compact inside one sign-controlled chart. The exterior
derivative and the change of measure are both the actual operators. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge Ch30ActualVolumeStokes Ch16LocalExteriorCalculus

section Degree
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k l : ℕ}

def actualFormDegreeCast (h : k=l) (A : Form E M k) : Form E M l := h ▸ A

theorem actual_form_degree_cast_smooth (h : k=l) (A : Form E M k) (hA : A.IsSmooth) :
    (actualFormDegreeCast h A).IsSmooth := by
  subst l
  exact hA

theorem actual_form_degree_cast_inChart_apply (h : k=l) (A : Form E M k)
    (p : M) (y : E) (v : Fin l→E) :
    Form.inChart (actualFormDegreeCast h A) p y v = Form.inChart A p y (v ∘ Fin.cast h) := by
  subst l
  rfl

theorem actual_form_degree_cast_eq_zero_of (h : k=l) (A : Form E M k) (x : M)
    (hz : A x=0) : actualFormDegreeCast h A x=0 := by
  subst l
  exact hz

theorem actual_form_degree_cast_finsetSum {ι : Type*} (h : k=l) (s : Finset ι)
    (A : ι→Form E M k) :
    actualFormDegreeCast h (∑ i∈s,A i) = ∑ i∈s,actualFormDegreeCast h (A i) := by
  subst l
  rfl
end Degree

section Local
variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "CAm" => ES [⋀^Fin k]→L[ℝ]ℝ

theorem actual_exterior_derivative_zero_off_closed (A : Form ES M k)
    (K : Set M) (hK : IsClosed K) (hZ : ∀ x∉K,A x=0) (x : M) (hx : x∉K) :
    Form.exteriorDerivative A x=0 := by
  let c := chartAt ES x
  let y := c x
  have hxS : x∈c.source := mem_chart_source _ _
  have hy : y∈c.target := c.map_source hxS
  have hyK : c.symm y∉K := by rw [c.left_inv hxS]; exact hx
  have hNear : c.symm ⁻¹' Kᶜ ∈𝓝 y :=
    (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hy)).preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hyK)
  have h0 : Form.inChart A x =ᶠ[𝓝 y] Function.const ES (0:CAm) := by
    filter_upwards [hNear] with z hz
    change (A (c.symm z)).compContinuousLinearMap (mfderiv IE IE c.symm z) = 0
    rw [hZ _ hz]
    ext v
    rfl
  change (extDerivWithin (Form.inChart A x) c.target y).compContinuousLinearMap (mfderiv IE IE c x)=0
  have hz : extDerivWithin (Form.inChart A x) c.target y=0 := by
    unfold extDerivWithin
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy),h0.fderiv_eq,fderiv_const]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=k) ℝ ES ℝ).map_zero
  rw [hz]
  ext v
  rfl

variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem actual_oriented_native_compact_chart_stokes
    (hdeg : k+1=2*n) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (A : Form ES M k) (hA : A.IsSmooth) (p : M)
    (U : Set ES) (hU : IsOpen U) (hT : U ⊆ (chartAt ES p).target)
    (K : Set M) (hK : IsCompact K) (hKW : K ⊆ (chartAt ES p).symm '' U)
    (hZ : ∀ x∉K,A x=0)
    (ε : ℝ) (hε : ∀ y∈U, |actualSignedLiouvilleInChart w p y|=ε * actualSignedLiouvilleInChart w p y) :
    actualOrientedTopIntegral w η (actualFormDegreeCast hdeg (Form.exteriorDerivative A))=0 := by
  let D := actualFormDegreeCast hdeg (Form.exteriorDerivative A)
  let c := chartAt ES p
  let W := c.symm '' U
  let L := c '' K
  have hW : IsOpen W := c.isOpen_image_symm_of_subset_target hU hT
  have hKS : K ⊆ c.source := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hKW hx
    exact c.map_target (hT hy)
  have hL : IsCompact L := hK.image_of_continuousOn (c.continuousOn.mono hKS)
  have hLU : L ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hKW hx
    rwa [c.right_inv (hT hy)]
  have hzC (y : ES) (hy : y∈U) (hyL : y∉L) : Form.inChart A p y=0 := by
    have hyK : c.symm y∉K := by
      intro h
      exact hyL ⟨c.symm y,h,c.right_inv (hT hy)⟩
    change (A (c.symm y)).compContinuousLinearMap (mfderiv IE IE c.symm y)=0
    rw [hZ _ hyK]
    ext v
    rfl
  have hsupp : Function.support (actualOrientedTopRatio w D) ⊆ W := by
    intro x hx
    by_contra hxW
    have hz := actual_exterior_derivative_zero_off_closed A K hK.isClosed hZ x
      (fun h=>hxW (hKW h))
    have hzD : D x=0 := actual_form_degree_cast_eq_zero_of hdeg _ x hz
    exact hx (by simp [actualOrientedTopRatio,hzD])
  have hD : D.IsSmooth := actual_form_degree_cast_smooth hdeg _
    (exteriorDerivative_isSmooth A hA)
  have hLoc (y : ES) (hy : y∈U) :
      Form.inChart D p y (actualLiouvilleOrderedBasis n)=extDerivWithin (Form.inChart A p) U y ((actualLiouvilleOrderedBasis n) ∘ Fin.cast hdeg) := by
    rw [actual_form_degree_cast_inChart_apply,exteriorDerivative_inChart _ hA p y (hT hy)]
    unfold extDerivWithin
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds (hT hy)),
      fderivWithin_of_mem_nhds (hU.mem_nhds hy)]
  have hEuclid := actual_compact_open_euclidean_stokes (volume : Measure ES)
    U L hU hL hLU (Form.inChart A p) ((hA p).mono hT) hzC ((actualLiouvilleOrderedBasis n) ∘ Fin.cast hdeg)
  have hLoc0 : (∫ y in U,Form.inChart D p y (actualLiouvilleOrderedBasis n) ∂volume)=0 :=
    (setIntegral_congr_fun hU.measurableSet hLoc).trans hEuclid
  change (∫ x,actualOrientedTopRatio w D x ∂η.measure)=0
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=W) (fun x hx =>
    Function.notMem_support.mp (fun h=>hx (hsupp h))),
    actual_oriented_top_set_integral_chart w η D hD p U hU.measurableSet hT ε hε,hLoc0,mul_zero]
end Local

#print axioms actual_form_degree_cast_inChart_apply
#print axioms actual_exterior_derivative_zero_off_closed
#print axioms actual_oriented_native_compact_chart_stokes
end CannasHarness.Smooth.Ch30NativeVolume
