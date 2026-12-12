import CannasHarness.Chapter11HoferNativeCRTrueWeakHessianCutoffLimit

/-! Restrict the passed cutoff energy to a genuine open plateau.
Retain the original coefficient, actual energies and explicit cutoff constants. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19200000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_true_weak_Hessian_open_plateau_L2
    (a b c d : ℝ) (A : P→O) (χ : P→ℝ) (q Hs Ht F : P→W)
    (hE : NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ q Hs Ht F)
    (S : Set P) (hS : IsOpen S) (hSR : S⊆nativeHoferCRTestRectangle a b c d)
    (hOne : EqOn χ (fun _=>(1:ℝ)) S) :
    (∫ z in S,‖Hs z‖^2 ∂ν)+(∫ z in S,‖Ht z‖^2 ∂ν)≤
      4*nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffForce A χ q F z)) := by
  let R := nativeHoferCRTestRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  have hDerivative (z : P) (hz : z∈S) : fderiv ℝ χ z=0 := by
    have hN : ∀ᶠ x in 𝓝 z,x∈S := hS.mem_nhds hz
    have hh : χ=ᶠ[𝓝 z](fun _ : P=>(1:ℝ)) := hN.mono (fun _ hx=>hOne hx)
    exact hh.fderiv_eq.trans (fderiv_const_apply (𝕜:=ℝ) (x:=z) (1:ℝ))
  have hBound (H : P→W) (e : P) (hH : MemLp H 2 μ)
      (hJ : MemLp (nativeHoferCRWeakCutoffJet χ q H e) 2 μ) :
      (∫ z in S,‖H z‖^2 ∂ν)≤nativeHoferCRRectIntegral a b c d
        (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffJet χ q H e z)) := by
    let G := nativeHoferCRWeakCutoffJet χ q H e
    have hI := native_hofer_CR_coordSquare_integrable_of_memLp μ G hJ
    have hM := Measure.restrict_mono_set ν hSR
    calc
      _≤∫ z in S,nativeHoferCRCoordSquare (G z) ∂ν := by
        apply integral_mono_ae
          ((MemLp.integrable_norm_pow (p:=2) hH (by decide)).mono_measure hM)
          (hI.mono_measure hM)
        filter_upwards [ae_restrict_mem (μ:=ν) hS.measurableSet] with z hz
        have he : G z=H z := by
          change χ z • H z+fderiv ℝ χ z e • q z=H z
          rw [hOne hz,hDerivative z hz]
          simp
        change ‖H z‖^2≤nativeHoferCRCoordSquare (G z)
        rw [he]
        exact (native_hofer_CR_four_coordinate_square_bounds (H z)).1
      _≤_ := integral_mono_measure hM (ae_of_all _ (fun z=>native_hofer_CR_coord_square_nonneg (G z))) hI
  exact (add_le_add (hBound Hs domainS hE.hessian_s_mem hE.cutoff_s_mem)
    (hBound Ht domainT hE.hessian_t_mem hE.cutoff_t_mem)).trans hE.energy

theorem native_hofer_CR_cutoff_force_numeric_energy
    (a b c d : ℝ) (A : P→O) (χ : P→ℝ) (q Hs Ht F : P→W)
    (hE : NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ q Hs Ht F)
    (Mχ Ms Mt MA : NNReal)
    (hBounds : ∀ z∈nativeHoferCRClosedRectangle a b c d,
      ‖χ z‖≤(Mχ:ℝ) ∧ ‖fderiv ℝ χ z domainS‖≤(Ms:ℝ) ∧
      ‖fderiv ℝ χ z domainT‖≤(Mt:ℝ) ∧ ‖A z‖≤(MA:ℝ)) :
    nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffForce A χ q F z))≤
      8*((Mχ:ℝ)^2*nativeHoferCRRectIntegral a b c d (fun z=>‖F z‖^2)+
        ((Mt:ℝ)+(Ms:ℝ)*(MA:ℝ))^2*nativeHoferCRRectIntegral a b c d (fun z=>‖q z‖^2)) := by
  let μ := nativeHoferCRRectMeasure a b c d
  let L : ℝ := (Mt:ℝ)+(Ms:ℝ)*(MA:ℝ)
  let g := nativeHoferCRWeakCutoffForce A χ q F
  let X := fun z=>((Mχ:ℝ)^2)*‖F z‖^2
  let Y := fun z=>L^2*‖q z‖^2
  have hX : Integrable X μ := (MemLp.integrable_norm_pow (p:=2) hE.force_mem (by decide)).const_mul _
  have hY : Integrable Y μ := (MemLp.integrable_norm_pow (p:=2) hE.value_mem (by decide)).const_mul _
  have hI := native_hofer_CR_coordSquare_integrable_of_memLp μ g hE.cutoff_force_mem
  have hB (z : P) (hz : z∈nativeHoferCRClosedRectangle a b c d) : nativeHoferCRCoordSquare (g z)≤8*(X z+Y z) := by
    obtain ⟨hc,hs,ht,hA⟩ := hBounds z hz
    let e := nativeHoferCRTestCutoffError A χ q z
    have hp : ‖χ z • F z‖≤(Mχ:ℝ)*‖F z‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    have hAq : ‖A z (q z)‖≤(MA:ℝ)*‖q z‖ :=
      ((A z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have he : ‖e‖≤L*‖q z‖ := by
      change ‖fderiv ℝ χ z domainT • q z-fderiv ℝ χ z domainS • A z (q z)‖≤_
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul]
      calc
        _≤(Mt:ℝ)*‖q z‖+(Ms:ℝ)*((MA:ℝ)*‖q z‖) := add_le_add
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
          (mul_le_mul hs hAq (norm_nonneg _) Ms.coe_nonneg)
        _=_ := by dsimp [L]; ring
    have hPX : ‖χ z • F z‖^2≤X z := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ _)
    have hEY : ‖e‖^2≤Y z := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (mul_pow _ _ _)
    change nativeHoferCRCoordSquare (χ z • F z+e)≤_
    have hAdd := native_hofer_CR_four_coordinate_square_add_le (χ z • F z) e
    have hC₁ := (native_hofer_CR_four_coordinate_square_bounds (χ z • F z)).2
    have hC₂ := (native_hofer_CR_four_coordinate_square_bounds e).2
    linarith
  calc
    _≤∫ z,(8:ℝ)*(X z+Y z) ∂μ := by
      apply integral_mono_ae hI ((hX.add hY).const_mul 8)
      filter_upwards [ae_restrict_mem (μ:=ν) (native_hofer_CR_rectangle_measurable a b c d)] with z hz
      exact hB z (native_hofer_CR_rectangle_subset_closed a b c d hz)
    _=_ := by
      rw [integral_const_mul,integral_add hX hY]
      change 8*((∫ z,(Mχ:ℝ)^2*‖F z‖^2 ∂μ)+(∫ z,L^2*‖q z‖^2 ∂μ))=_
      rw [integral_const_mul,integral_const_mul]
      rfl

theorem native_hofer_CR_true_weak_Hessian_quantitative_plateau
    (a b c d : ℝ) (A : P→O) (χ : P→ℝ) (q Hs Ht F : P→W)
    (hE : NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ q Hs Ht F)
    (S : Set P) (hS : IsOpen S) (hSR : S⊆nativeHoferCRTestRectangle a b c d)
    (hOne : EqOn χ (fun _=>(1:ℝ)) S) (Mχ Ms Mt MA : NNReal)
    (hBounds : ∀ z∈nativeHoferCRClosedRectangle a b c d,
      ‖χ z‖≤(Mχ:ℝ) ∧ ‖fderiv ℝ χ z domainS‖≤(Ms:ℝ) ∧
      ‖fderiv ℝ χ z domainT‖≤(Mt:ℝ) ∧ ‖A z‖≤(MA:ℝ)) :
    (∫ z in S,‖Hs z‖^2 ∂ν)+(∫ z in S,‖Ht z‖^2 ∂ν)≤
      32*((Mχ:ℝ)^2*nativeHoferCRRectIntegral a b c d (fun z=>‖F z‖^2)+
        ((Mt:ℝ)+(Ms:ℝ)*(MA:ℝ))^2*nativeHoferCRRectIntegral a b c d (fun z=>‖q z‖^2)) := by
  have hh := native_hofer_CR_true_weak_Hessian_open_plateau_L2 a b c d A χ q Hs Ht F hE S hS hSR hOne
  have hd := native_hofer_CR_cutoff_force_numeric_energy a b c d A χ q Hs Ht F hE Mχ Ms Mt MA hBounds
  linarith

theorem actual_native_hofer_reflected_true_Hessian_cutoff_energy
    (M : NativeHoferCRMollifierSequence)
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let Q := nativeHoferCRWeakFirst f
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v
      (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧
      (∀ z∈ball p ε,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) ∧
      ∃ H : Fin 2→Fin 2→P→W,
        NativeHoferCRSameSmoothedMapStrongTwo M p ε (ε/2) f H ∧
        ∀ (a b c d : ℝ),nativeHoferCRClosedRectangle a b c d⊆ball p (ε/2)→
          ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
            ∀ i,NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ (Q i) (H i 0) (H i 1) (F i) := by
  obtain ⟨ε,hε,hB,H,K,h⟩ := actual_native_hofer_reflected_same_map_quantitative_CR_defects
    M C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  exact ⟨ε,hε,hB,h.near,H,h.approximation,fun a b c d hRect χ hχ hχS i=>
    native_hofer_CR_true_Hessian_cutoff_energy_limit M p ε hε _ _ H _ K h a b c d hRect χ hχ hχS i⟩

#print axioms native_hofer_CR_true_weak_Hessian_open_plateau_L2
#print axioms native_hofer_CR_true_weak_Hessian_quantitative_plateau
#print axioms actual_native_hofer_reflected_true_Hessian_cutoff_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
