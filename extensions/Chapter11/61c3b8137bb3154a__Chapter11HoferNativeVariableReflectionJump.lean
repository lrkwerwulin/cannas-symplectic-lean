import CannasHarness.Chapter11HoferNativeVariableReflectionAlgebra

/-! The exact two-sided trace of the reflected variable coefficient,
and the necessary and sufficient condition for continuity at each
edge point. Both one-sided filters are genuinely nontrivial. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferCROpenRight : Set P := {z|0<z.1}

theorem native_hofer_CR_open_right_isOpen : IsOpen nativeHoferCROpenRight :=
  isOpen_lt continuous_const continuous_fst

theorem native_hofer_CR_closure_open_right : closure nativeHoferCROpenRight=nativeHoferCRClosedRight := by
  have he : nativeHoferCROpenRight=Ioi (0:ℝ)×ˢ (univ:Set ℝ) := by
    ext z
    simp [nativeHoferCROpenRight]
  rw [he,closure_prod_eq,closure_Ioi,closure_univ]
  ext z
  simp [nativeHoferCRClosedRight]

theorem native_hofer_CR_left_closed_right_open_union (U : Set P) :
    (U∩nativeHoferCRClosedLeft)∪(U∩nativeHoferCROpenRight)=U := by
  ext z
  constructor
  · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
  · intro hz
    by_cases hn : z.1≤0
    · exact Or.inl ⟨hz,hn⟩
    · exact Or.inr ⟨hz,lt_of_not_ge hn⟩

theorem native_hofer_CR_edge_nontrivial_one_sided_filters {U : Set P} (hU : IsOpen U) {z : P}
    (hz : z∈U) (hz0 : z.1=0) :
    (𝓝[U∩nativeHoferCROpenLeft] z).NeBot ∧ (𝓝[U∩nativeHoferCROpenRight] z).NeBot := by
  have hl : z∈closure nativeHoferCROpenLeft := by
    rw [native_hofer_CR_closure_open_left]
    exact le_of_eq hz0
  have hr : z∈closure nativeHoferCROpenRight := by
    rw [native_hofer_CR_closure_open_right]
    exact le_of_eq hz0.symm
  have hl' : 𝓝[U∩nativeHoferCROpenLeft] z=𝓝[nativeHoferCROpenLeft] z :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz))
  have hr' : 𝓝[U∩nativeHoferCROpenRight] z=𝓝[nativeHoferCROpenRight] z :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz))
  exact ⟨hl'.symm ▸ mem_closure_iff_nhdsWithin_neBot.mp hl,hr'.symm ▸ mem_closure_iff_nhdsWithin_neBot.mp hr⟩

/-- Continuous data on both closed sides of the same open domain
paste on their union. No claim about a differentiability gain. -/
theorem native_hofer_continuousOn_from_closed_sides {Y : Type*} [TopologicalSpace Y]
    (F : P→Y) {U : Set P} (hL : ContinuousOn F (U∩nativeHoferCRClosedLeft))
    (hQ : ContinuousOn F (U∩nativeHoferCRClosedRight)) : ContinuousOn F U := by
  intro z hz
  have hLC : closure (U∩nativeHoferCRClosedLeft)⊆nativeHoferCRClosedLeft :=
    closure_minimal inter_subset_right native_hofer_CR_closed_left_isClosed
  have hQC : closure (U∩nativeHoferCRClosedRight)⊆nativeHoferCRClosedRight :=
    closure_minimal inter_subset_right native_hofer_CR_closed_right_isClosed
  have hl : ContinuousWithinAt F (U∩nativeHoferCRClosedLeft) z := by
    by_cases h : z∈U∩nativeHoferCRClosedLeft
    · exact hL z h
    · exact continuousWithinAt_of_notMem_closure (fun H=>h ⟨hz,hLC H⟩)
  have hq : ContinuousWithinAt F (U∩nativeHoferCRClosedRight) z := by
    by_cases h : z∈U∩nativeHoferCRClosedRight
    · exact hQ z h
    · exact continuousWithinAt_of_notMem_closure (fun H=>h ⟨hz,hQC H⟩)
  rw [←native_hofer_CR_pieces_union U]
  exact hl.union hq

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => V×V

/-- Reflect the coefficient along the actual curve as a source-field.
This is not an assertion of a single reflected target-only extension. -/
def nativeHoferVariableCoefficientExtension (B : P→(W→L[ℝ]W)) (z : P) : W→L[ℝ]W :=
  if z.1≤0 then B z else nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z))

theorem native_hofer_variable_coefficient_left (B : P→(W→L[ℝ]W)) {z : P}
    (hz : z∈nativeHoferCRClosedLeft) : nativeHoferVariableCoefficientExtension B z=B z := if_pos hz

theorem native_hofer_variable_coefficient_open_right (B : P→(W→L[ℝ]W)) {z : P}
    (hz : z∈nativeHoferCROpenRight) :
    nativeHoferVariableCoefficientExtension B z=nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z)) :=
  if_neg (not_le.mpr hz)

theorem native_hofer_variable_coefficient_closed_right (B : P→(W→L[ℝ]W)) {U : Set P}
    (hEdge : ∀ z∈U,z.1=0→nativeHoferBoundaryAnticommutes (B z)) {z : P}
    (hz : z∈U∩nativeHoferCRClosedRight) :
    nativeHoferVariableCoefficientExtension B z=nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z)) := by
  rcases lt_or_eq_of_le (show 0≤z.1 from hz.2) with hp|he
  · exact native_hofer_variable_coefficient_open_right B hp
  · rw [native_hofer_variable_coefficient_left B (le_of_eq he.symm),native_hofer_source_mirror_fixed he.symm]
    exact ((native_hofer_reflected_coefficient_eq_iff _).mpr (hEdge z hz.1 he.symm)).symm

theorem native_hofer_reflected_right_formula_continuousOn (B : P→(W→L[ℝ]W)) {U : Set P}
    (hMirror : MapsTo nativeHoferSourceMirror U U) (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft)) :
    ContinuousOn (fun z=>nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z))) (U∩nativeHoferCRClosedRight) :=
  native_hofer_reflected_coefficient_continuous.comp_continuousOn
    (hB.comp nativeHoferSourceMirror.continuous.continuousOn (native_hofer_source_mirror_maps_closed_pieces hMirror))

theorem actual_native_hofer_variable_coefficient_one_sided_limits
    (B : P→(W→L[ℝ]W)) {U : Set P} (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft)) {z : P} (hz : z∈U) (hz0 : z.1=0) :
    Tendsto (nativeHoferVariableCoefficientExtension B) (𝓝[U∩nativeHoferCROpenLeft] z) (𝓝 (B z)) ∧
    Tendsto (nativeHoferVariableCoefficientExtension B) (𝓝[U∩nativeHoferCROpenRight] z)
      (𝓝 (nativeHoferReflectedCoefficient (B z))) := by
  have hL : z∈U∩nativeHoferCRClosedLeft := ⟨hz,le_of_eq hz0⟩
  have hQ : z∈U∩nativeHoferCRClosedRight := ⟨hz,le_of_eq hz0.symm⟩
  have hLeft : U∩nativeHoferCROpenLeft⊆U∩nativeHoferCRClosedLeft :=
    fun w hw=>⟨hw.1,show w.1≤0 from (show w.1<0 from hw.2).le⟩
  have hRight : U∩nativeHoferCROpenRight⊆U∩nativeHoferCRClosedRight :=
    fun w hw=>⟨hw.1,show 0≤w.1 from (show 0<w.1 from hw.2).le⟩
  constructor
  · have hEq : B=ᶠ[𝓝[U∩nativeHoferCROpenLeft] z] nativeHoferVariableCoefficientExtension B := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (native_hofer_variable_coefficient_left B (hLeft hw).2).symm
    exact ((hB z hL).mono hLeft).congr' hEq
  · let F := fun w=>nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror w))
    have hEq : F=ᶠ[𝓝[U∩nativeHoferCROpenRight] z] nativeHoferVariableCoefficientExtension B := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (native_hofer_variable_coefficient_open_right B hw.2).symm
    have ht : Tendsto F (𝓝[U∩nativeHoferCROpenRight] z) (𝓝 (F z)) :=
      (((native_hofer_reflected_right_formula_continuousOn B hMirror hB) z hQ).mono hRight)
    have he : F z=nativeHoferReflectedCoefficient (B z) :=
      congrArg (fun w=>nativeHoferReflectedCoefficient (B w)) (native_hofer_source_mirror_fixed hz0)
    exact he ▸ ht.congr' hEq

/-- No smallness or differentiability assumption can replace this
exact trace relation for continuity of the reflected coefficient. -/
theorem actual_native_hofer_variable_coefficient_continuousAt_iff
    (B : P→(W→L[ℝ]W)) {U : Set P} (hU : IsOpen U) (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft)) {z : P} (hz : z∈U) (hz0 : z.1=0) :
    ContinuousAt (nativeHoferVariableCoefficientExtension B) z ↔ nativeHoferBoundaryAnticommutes (B z) := by
  let F := nativeHoferVariableCoefficientExtension B
  have hL : z∈U∩nativeHoferCRClosedLeft := ⟨hz,le_of_eq hz0⟩
  have hAt : F z=B z := native_hofer_variable_coefficient_left B hL.2
  have hRight := (actual_native_hofer_variable_coefficient_one_sided_limits B hMirror hB hz hz0).2
  rw [←native_hofer_reflected_coefficient_eq_iff (B z)]
  constructor
  · intro hC
    letI : (𝓝[U∩nativeHoferCROpenRight] z).NeBot :=
      (native_hofer_CR_edge_nontrivial_one_sided_filters hU hz hz0).2
    have hCr : Tendsto F (𝓝[U∩nativeHoferCROpenRight] z) (𝓝 (F z)) := hC.continuousWithinAt
    exact (tendsto_nhds_unique hRight hCr).trans hAt
  · intro hEq
    have hl : ContinuousWithinAt F (U∩nativeHoferCRClosedLeft) z :=
      (hB z hL).congr (fun _ hy=>native_hofer_variable_coefficient_left B hy.2) hAt
    have hr : ContinuousWithinAt F (U∩nativeHoferCROpenRight) z := by
      change Tendsto F (𝓝[U∩nativeHoferCROpenRight] z) (𝓝 (F z))
      rw [hAt,←hEq]
      exact hRight
    have hp := hl.union hr
    rw [native_hofer_CR_left_closed_right_open_union] at hp
    exact hp.continuousAt (hU.mem_nhds hz)

theorem actual_native_hofer_variable_coefficient_continuousOn_iff
    (B : P→(W→L[ℝ]W)) {U : Set P} (hU : IsOpen U) (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft)) :
    ContinuousOn (nativeHoferVariableCoefficientExtension B) U ↔
      ∀ z∈U,z.1=0→nativeHoferBoundaryAnticommutes (B z) := by
  constructor
  · intro hc z hz hz0
    exact (actual_native_hofer_variable_coefficient_continuousAt_iff B hU hMirror hB hz hz0).mp
      ((hc z hz).continuousAt (hU.mem_nhds hz))
  · intro hEdge
    exact native_hofer_continuousOn_from_closed_sides _
      (hB.congr (fun _ hz=>native_hofer_variable_coefficient_left B hz.2))
      ((native_hofer_reflected_right_formula_continuousOn B hMirror hB).congr
        (fun _ hz=>native_hofer_variable_coefficient_closed_right B hEdge hz))

theorem actual_native_hofer_variable_coefficient_jump
    (B : P→(W→L[ℝ]W)) {U : Set P} (hU : IsOpen U) (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hB : ContinuousOn B (U∩nativeHoferCRClosedLeft)) {z : P} (hz : z∈U) (hz0 : z.1=0)
    (hNot : ¬nativeHoferBoundaryAnticommutes (B z)) :
    nativeHoferReflectedCoefficient (B z)-B z≠0 ∧
      ¬ContinuousAt (nativeHoferVariableCoefficientExtension B) z := by
  exact ⟨fun h=>hNot ((native_hofer_reflected_coefficient_eq_iff _).mp (sub_eq_zero.mp h)),
    fun h=>hNot ((actual_native_hofer_variable_coefficient_continuousAt_iff B hU hMirror hB hz hz0).mp h)⟩

#print axioms native_hofer_CR_edge_nontrivial_one_sided_filters
#print axioms native_hofer_continuousOn_from_closed_sides
#print axioms actual_native_hofer_variable_coefficient_one_sided_limits
#print axioms actual_native_hofer_variable_coefficient_continuousAt_iff
#print axioms actual_native_hofer_variable_coefficient_continuousOn_iff
#print axioms actual_native_hofer_variable_coefficient_jump
end CannasHarness.Smooth.Ch11HoferNativeBoundary
