import CannasHarness.Chapter11HoferNativeRealBoundaryCauchyRiemann

/-! A common smaller true coordinate ball makes the actual first-order
CR coefficients as close as prescribed to their standard center
matrix, uniformly over the original compact regular block. This is
a C⁰ coefficient assertion, not a bound on any coefficient derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy

/-- On a real ambient neighborhood of a compact set, continuity
gives a common coefficient modulus for points off the compact set. -/
theorem native_hofer_compact_neighborhood_coefficient_variation
    {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup B] (C : F→B) {K U : Set F} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) (hC : ContinuousOn C U) {ε : ℝ} (hε : 0<ε) :
    ∃ d : ℝ,0<d ∧ ∀ x∈K,∀ y : F,dist y x<d→y∈U ∧ ‖C y-C x‖<ε := by
  obtain ⟨ρ,hρ,hPad⟩ := hK.exists_cthickening_subset_open hU hKU
  have hCp : ContinuousOn C (cthickening ρ K) := hC.mono hPad
  obtain ⟨d,hd,hdC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous hCp) ε hε
  refine ⟨min ρ d,lt_min hρ hd,fun x hx y he=>?_⟩
  have hx' : x∈cthickening ρ K := self_subset_cthickening K hx
  have hy' : y∈cthickening ρ K := thickening_subset_cthickening ρ K
    (mem_thickening_iff.mpr ⟨x,hx,he.trans_le (min_le_left _ _)⟩)
  exact ⟨hPad hy',by simpa only [dist_eq_norm] using hdC y hy' x hx' (he.trans_le (min_le_right _ _))⟩

local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Z" => P×P
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E

/-- The unchanged compact regular block has one genuine open chart
radius and one smaller positive coefficient radius, chosen for a
given tolerance. The whole chart, the genuine native real slice,
and the actual coordinate operator are used, not independent data.
Continuity of the true ambient coefficient near the boundary is explicit. -/
theorem actual_native_hofer_uniform_small_boundary_coefficients
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJamb : ContinuousOn (nativeHoferAmbientCoordinateJ α R J anchor) (nativeHoferTargetExit (E:=E) anchor).source)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U)
    {ε : ℝ} (hε : 0<ε) :
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
    let Φ := nativeHoferFrozenNormalChart α R J anchor ι height
    let G := nativeHoferTargetExit (E:=E) anchor
    ∃ (r b η δ : ℝ),0<r ∧ 0<b ∧ 0<η ∧ 0<δ ∧ δ≤r ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b,
        let W := q.chart.trans G
        let C := (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))
        W.source=ball (0:Z) r ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        (∀ s∈ball (0:P) r,p+s∈U ∧ η≤nativeCharacteristicColumnMax α ι (p+s) ∧
          W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0)) ∧
        (∀ y∈W.target,(W.symm y).2=0 ↔ y∈(fun s : P=>(height,ι (p+s))) '' ball (0:P) r) ∧
        C 0=nativeHoferBoundaryStandardJ ∧ ContinuousOn C W.source ∧
        (∀ z∈W.source,∀ w,C z (C z w)=-w) ∧
        ∀ z∈ball (0:Z) δ,‖C z-nativeHoferBoundaryStandardJ‖<ε := by
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
  let Φ := nativeHoferFrozenNormalChart α R J anchor ι height
  let H := nativeHoferChartedHeightDisk (E:=E) anchor ι height
  let G := nativeHoferTargetExit (E:=E) anchor
  let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
  let C₀ := Cₐ∘H
  let S : Z→L[ℝ]Z := nativeHoferBoundaryStandardJ
  have hKU : K⊆U := fun _ hp=>(hReg hp).1
  have hH : ContDiffOn ℝ ∞ H U := native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMaps
  have hHK : MapsTo H K G.source := fun p hp=>
    ⟨mem_univ _,(extChartAt IE anchor).map_source (hMaps (hKU hp))⟩
  have hHc := hH.continuousOn.mono hKU
  have hKc : IsCompact (H '' K) := hK.image_of_continuousOn hHc
  have hC₀ : ContinuousOn C₀ K := hJamb.comp hHc hHK
  have hCeq (p : P) (hp : p∈K) :
      C₀ p=nativeHoferChartedCylindricalJ α R J anchor (ι p) :=
    native_hofer_ambient_coordinate_J_on_target α R J anchor (height,ι p) ⟨mem_univ _,hMaps (hKU hp)⟩
  have hJc : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K :=
    hC₀.congr (fun p hp=>(hCeq p hp).symm)
  have hAc : ContinuousOn A K :=
    actual_native_hofer_chart_adapted_continuousOn α R J anchor ι height hU hι hMaps hKU hJc
  obtain ⟨r,b,η,hr,hb,hη,hPack⟩ := actual_native_hofer_uniform_nonlinear_boundary_chart he α hα R hR J hJ hJ₂
    anchor ι height hU hι hMaps hInj hJc hK hReg
  obtain ⟨a₀,ha₀⟩ := (hK.image_of_continuousOn hAc.norm).bddAbove
  obtain ⟨j₀,hj₀⟩ := (hK.image_of_continuousOn hC₀.norm).bddAbove
  let M₁ := max 0 a₀ + b/2
  let M₂ := max 0 j₀
  let I := (b/2)⁻¹
  let B := I*(M₁+(M₂+1))
  have hM₁ : 0<M₁ := add_pos_of_nonneg_of_pos (le_max_left _ _) (half_pos hb)
  have hM₂ : 0≤M₂ := le_max_left _ _
  have hI : 0<I := inv_pos.mpr (half_pos hb)
  have hB : 0<B := mul_pos hI (add_pos_of_pos_of_nonneg hM₁ (by linarith))
  let τ := ε/(2*B)
  have hτ : 0<τ := div_pos hε (by positivity)
  have hτe : τ*(2*B)=ε := div_mul_cancel₀ _ (ne_of_gt (by positivity))
  have hHalf : τ*B=ε/2 := by nlinarith only [hτe]
  obtain ⟨dJ,hdJ,hVar⟩ := native_hofer_compact_neighborhood_coefficient_variation Cₐ
    hKc G.open_source (by rintro _ ⟨p,hp,rfl⟩; exact hHK hp) hJamb hτ
  obtain ⟨dD,hdD,hDer⟩ := native_hofer_compact_derivative_translation_margin H hU hK hKU hH hτ
  let δ := min r (min dD (dJ/M₁))
  have hδ : 0<δ := lt_min hr (lt_min hdD (div_pos hdJ hM₁))
  have hδr : δ≤r := min_le_left _ _
  have hδD : δ≤dD := (min_le_right _ _).trans (min_le_left _ _)
  have hδJ : δ≤dJ/M₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,b,η,δ,hr,hb,hη,hδ,hδr,fun p hp=>?_⟩
  obtain ⟨q,hW,hSmooth,hBack,hImg,hAt0,hSlice,hReal⟩ := hPack p hp
  let W := q.chart.trans G
  let C := (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))
  have hT : MapsTo q.chart q.chart.source G.source := by rw [q.map_eq,q.source_eq]; exact hImg
  have hpι := hMaps (hKU hp)
  have hc : C 0=S := actual_native_hofer_boundary_coordinate_J_at_center α R hR J hJ hJ₂ anchor ι height p
    q hpι hr hAt0
  have hsC : W.source=q.chart.source := hW.trans q.source_eq.symm
  have hCc : ContinuousOn C W.source := by
    rw [hsC]
    exact actual_native_hofer_boundary_coordinate_J_continuousOn α R J anchor ι height p q hJamb hT
  have hSq (z : Z) (hz : z∈W.source) (w : Z) : C z (C z w)=-w := by
    have hz' : z∈q.chart.source := hsC ▸ hz
    exact actual_native_hofer_boundary_coordinate_J_square α R hR J hJ hJ₂ anchor ι height p q hz' (hT hz') w
  refine ⟨q,hW,hSmooth,hBack,hSlice,hReal,hc,hCc,hSq,fun z hz=>?_⟩
  have hzN := mem_ball_zero_iff.mp hz
  have hzR : z∈ball (0:Z) r := mem_ball_zero_iff.mpr (hzN.trans_le hδr)
  have hzS : z∈q.chart.source := q.source_eq.symm ▸ hzR
  have hA₀ : ‖A p‖≤max 0 a₀ := (ha₀ (show ‖A p‖∈(fun x=>‖A x‖) '' K from ⟨p,hp,rfl⟩)).trans
    (le_max_right _ _)
  have hJ₀ : ‖C₀ p‖≤M₂ := (hj₀ (show ‖C₀ p‖∈(fun x=>‖C₀ x‖) '' K from ⟨p,hp,rfl⟩)).trans
    (le_max_right _ _)
  have hNorm (w : Z) (hw : w∈ball (0:Z) r) : ‖fderiv ℝ q.chart w‖≤M₁ := by
    have hw' : w∈q.chart.source := q.source_eq.symm ▸ hw
    have hd : ‖fderiv ℝ q.chart w-A p‖≤b/2 := by rw [q.map_eq]; exact q.derivative_close w hw'
    calc
      _=‖fderiv ℝ q.chart w-A p+A p‖ := by rw [sub_add_cancel]
      _≤‖fderiv ℝ q.chart w-A p‖+‖A p‖ := norm_add_le _ _
      _≤b/2+max 0 a₀ := add_le_add hd hA₀
      _=M₁ := add_comm _ _
  have hDiffer (w : Z) (hw : w∈ball (0:Z) r) : DifferentiableAt ℝ q.chart w := by
    have hw' : w∈q.chart.source := q.source_eq.symm ▸ hw
    exact ((q.smooth_forward w hw').contDiffAt (q.chart.open_source.mem_nhds hw')).differentiableAt (by simp)
  have hq0 : q.chart 0=H p := by
    rw [q.map_eq]
    change nativeHoferFrozenNormalChart α R J anchor ι height p ((0:P),0)=_
    rw [native_hofer_frozen_normal_chart_slice,add_zero]
  have hDist : dist (q.chart z) (H p)<dJ := by
    rw [dist_eq_norm,←hq0]
    have hh := (convex_ball (0:Z) r).norm_image_sub_le_of_norm_fderiv_le hDiffer hNorm (mem_ball_self hr) hzR
    simp only [sub_zero] at hh
    refine hh.trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hM₁).mp (hzN.trans_le hδJ)
  have hVarJ : ‖Cₐ (q.chart z)-C₀ p‖<τ :=
    (hVar (H p) ⟨p,hp,rfl⟩ (q.chart z) hDist).2
  obtain ⟨hsU,hsD⟩ := hDer p hp z.1 ((norm_fst_le z).trans_lt (hzN.trans_le hδD))
  have hdiffer := ((hH _ hsU).contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)
  have hVarD : ‖fderiv ℝ q.chart z-A p‖≤τ := by
    rw [q.map_eq]
    exact (native_hofer_frozen_normal_chart_derivative_remainder α R J anchor ι height p z hdiffer).trans hsD
  have hInter (w : Z) : C₀ p (A p w)=A p (S w) := by
    rw [hCeq p hp]
    exact native_hofer_boundary_center_intertwines α R hR J hJ hJ₂ anchor ι height p hpι w
  let L := fderiv ℝ q.chart z
  let L' := fderiv ℝ q.chart.symm (q.chart z)
  have hL' : ‖L'‖≤I := q.inverse_derivative_bound _ (q.chart.map_source hzS)
  have hS : ‖S‖≤1 := native_hofer_boundary_standard_J_norm_le
  have hJTerm : ‖Cₐ (q.chart z)-C₀ p‖*‖L‖≤τ*M₁ :=
    mul_le_mul hVarJ.le (hNorm z hzR) (norm_nonneg _) hτ.le
  have hDTerm : (‖C₀ p‖+‖S‖)*‖L-A p‖≤(M₂+1)*τ :=
    mul_le_mul (add_le_add hJ₀ hS) hVarD (norm_nonneg _) (by linarith)
  change ‖C z-S‖<ε
  calc
    _≤‖L'‖*(‖Cₐ (q.chart z)-C₀ p‖*‖L‖+(‖C₀ p‖+‖S‖)*‖L-A p‖) :=
      native_hofer_boundary_conjugation_perturbation L (A p) L' (Cₐ (q.chart z)) (C₀ p) S
        (q.derivatives_inverse hzS).1 hInter
    _≤I*(τ*M₁+(M₂+1)*τ) :=
      mul_le_mul hL' (add_le_add hJTerm hDTerm) (by positivity) hI.le
    _=τ*B := by dsimp only [B]; ring
    _=ε/2 := hHalf
    _<ε := half_lt_self hε

#print axioms native_hofer_compact_neighborhood_coefficient_variation
#print axioms actual_native_hofer_uniform_small_boundary_coefficients
end CannasHarness.Smooth.Ch11HoferNativeBoundary
