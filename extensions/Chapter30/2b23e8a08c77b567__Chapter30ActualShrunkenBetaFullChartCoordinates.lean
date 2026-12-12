import CannasHarness.Chapter30ActualReducedBetaCoordinateJacobian

/-! Coordinate domains parametrize the ENTIRE actual shrunk native
opens. The actual overlap transition sends the whole first domain
ONTO the whole second one. No residual out-of-chart slice points
are silently dropped before the measure computation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2650000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta
open Ch30ActualReducedBeta

variable {V W L₁ L₂ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace L₁] [ChartedSpace V L₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace L₂] [ChartedSpace W L₂]
  {m : ℕ}
local notation "EU" => RealCoordinates (2*m)

def actualShrunkenChartCoordinates (a : EU≃L[ℝ]V) (p : L₁) (U : Opens L₁) : Set EU :=
  actualBetaChartDomain a p ∩ (actualBetaChartParam a p)⁻¹'(U:Set L₁)

theorem actual_beta_coord_maps_in_domain_and_param_inverse
    (a : EU≃L[ℝ]V) (p y : L₁) (hy : y∈(chartAt V p).source) :
    actualBetaChartCoord a p y∈actualBetaChartDomain a p ∧
      actualBetaChartParam a p (actualBetaChartCoord a p y)=y := by
  constructor
  · change a (a.symm ((chartAt V p) y))∈(chartAt V p).target
    rw [a.apply_symm_apply]
    exact (chartAt V p).map_source hy
  · change (chartAt V p).symm (a (a.symm ((chartAt V p) y)))=y
    rw [a.apply_symm_apply,(chartAt V p).left_inv hy]

theorem actual_beta_coord_param_inverse
    (a : EU≃L[ℝ]V) (p : L₁) (y : EU) (hy : y∈actualBetaChartDomain a p) :
    actualBetaChartCoord a p (actualBetaChartParam a p y)=y := by
  change a.symm ((chartAt V p) ((chartAt V p).symm (a y)))=y
  rw [(chartAt V p).right_inv hy,a.symm_apply_apply]

theorem actual_beta_chart_param_continuousOn (a : EU≃L[ℝ]V) (p : L₁) :
    ContinuousOn (actualBetaChartParam a p) (actualBetaChartDomain a p) :=
  (chartAt V p).continuousOn_symm.comp a.continuous.continuousOn (fun _ h=>h)

theorem actual_shrunken_chart_coordinates_open (a : EU≃L[ℝ]V) (p : L₁) (U : Opens L₁) :
    IsOpen (actualShrunkenChartCoordinates a p U) :=
  (actual_beta_chart_param_continuousOn a p).isOpen_inter_preimage
    (actual_beta_chart_domain_open a p) U.isOpen

/-- A homeomorphism onto the whole actual shrunken window. -/
def actualShrunkenChartHomeomorph (a : EU≃L[ℝ]V) (p : L₁) (U : Opens L₁)
    (hU : (U:Set L₁)⊆(chartAt V p).source) : actualShrunkenChartCoordinates a p U≃ₜU where
  toFun x := ⟨actualBetaChartParam a p x.val,x.property.2⟩
  invFun x := ⟨actualBetaChartCoord a p x.val,
    (actual_beta_coord_maps_in_domain_and_param_inverse a p x.val (hU x.property)).1,by
      change actualBetaChartParam a p (actualBetaChartCoord a p x.val)∈U
      rw [(actual_beta_coord_maps_in_domain_and_param_inverse a p x.val (hU x.property)).2]
      exact x.property⟩
  left_inv x := Subtype.ext (actual_beta_coord_param_inverse a p x.val x.property.1)
  right_inv x := Subtype.ext (actual_beta_coord_maps_in_domain_and_param_inverse a p x.val
    (hU x.property)).2
  continuous_toFun :=
    (continuousOn_iff_continuous_restrict.mp ((actual_beta_chart_param_continuousOn a p).mono
      inter_subset_left)).subtype_mk _
  continuous_invFun := by
    have hc : ContinuousOn (actualBetaChartCoord a p) U :=
      a.symm.continuous.comp_continuousOn ((chartAt V p).continuousOn.mono hU)
    exact (continuousOn_iff_continuous_restrict.mp hc).subtype_mk _

@[simp] theorem actual_shrunken_chart_homeomorph_val
    (a : EU≃L[ℝ]V) (p : L₁) (U : Opens L₁) (hU : (U:Set L₁)⊆(chartAt V p).source)
    (y : actualShrunkenChartCoordinates a p U) :
    (actualShrunkenChartHomeomorph a p U hU y).val=actualBetaChartParam a p y.val := rfl

theorem actual_beta_transition_complete_shrunken_coordinates
    (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W) (p : L₁) (q : L₂) (f : L₁→L₂)
    (U : Opens L₁) (V' : Opens L₂)
    (h₁ : (U:Set L₁)⊆(chartAt V p).source)
    (h₂ : (V':Set L₂)⊆(chartAt W q).source)
    (hUV : (V':Set L₂)=f '' (U:Set L₁)) :
    let A := actualShrunkenChartCoordinates a p U
    let t := actualBetaTransition a b p q f
    A⊆actualBetaOverlap (W:=W) a p q f ∧
      t '' A=actualShrunkenChartCoordinates b q V' := by
  let A := actualShrunkenChartCoordinates a p U
  let t := actualBetaTransition a b p q f
  have hA : A⊆actualBetaOverlap (W:=W) a p q f := by
    intro x hx
    refine ⟨hx.1,?_⟩
    apply h₂
    rw [hUV]
    exact ⟨actualBetaChartParam a p x,hx.2,rfl⟩
  refine ⟨hA,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hy',he⟩ := actual_beta_transition_maps_to_chart a b p q f z (hA hz)
    refine ⟨hy',?_⟩
    change actualBetaChartParam b q (t z)∈(V':Set L₂)
    rw [he,hUV]
    exact ⟨actualBetaChartParam a p z,hz.2,rfl⟩
  · intro hy
    have hyV : actualBetaChartParam b q y∈f '' (U:Set L₁) := by
      rw [←hUV]
      exact hy.2
    obtain ⟨z,hz,he⟩ := hyV
    let u := actualBetaChartCoord a p z
    obtain ⟨hu,huZ⟩ := actual_beta_coord_maps_in_domain_and_param_inverse a p z (h₁ hz)
    have hU : u∈A := by
      refine ⟨hu,?_⟩
      change actualBetaChartParam a p u∈(U:Set L₁)
      rw [huZ]
      exact hz
    refine ⟨u,hU,?_⟩
    change actualBetaChartCoord b q (f (actualBetaChartParam a p u))=y
    rw [huZ,he,actual_beta_coord_param_inverse b q y hy.1]

#print axioms actual_shrunken_chart_coordinates_open
#print axioms actualShrunkenChartHomeomorph
#print axioms actual_shrunken_chart_homeomorph_val
#print axioms actual_beta_transition_complete_shrunken_coordinates
end CannasHarness.Smooth.Ch30ActualInvariantBeta
