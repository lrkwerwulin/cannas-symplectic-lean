import CannasHarness.Chapter11HoferNativeCRInteriorUniformMollification

/-! One fixed buffered rectangle and its genuine norm-square cutoff
budget. All constants and the actual product volume are explicit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRSharedEnergy (p : P) (r : ℝ) (q : P→W) : ℝ :=
  ∫ z in ball p r,‖q z‖^2 ∂ν

def nativeHoferCRSharedCutoffBudget (m s t a : NNReal) (EF EQ : ℝ) : ℝ :=
  32*((m:ℝ)^2*EF+((t:ℝ)+(s:ℝ)*(a:ℝ))^2*EQ)

structure NativeHoferCRSharedCutoff (p : P) (r b : ℝ) (χ : P→ℝ) (m s t : NNReal) : Prop where
  radius_pos : 0<r
  buffered : r<b
  smooth : ContDiff ℝ 1 χ
  support : tsupport χ⊆ball p b
  plateau : EqOn χ (fun _=>(1:ℝ)) (ball p r)
  bounds : ∀ z∈closedBall p b,‖χ z‖≤(m:ℝ) ∧
    ‖fderiv ℝ χ z domainS‖≤(s:ℝ) ∧ ‖fderiv ℝ χ z domainT‖≤(t:ℝ)

structure NativeHoferCRSharedWeakRow (p : P) (r : ℝ) (A : P→O)
    (q : P→W) (H : Fin 2→P→W) (F : P→W) : Prop where
  value_mem : MemLp q 2 (Measure.restrict ν (ball p r))
  hessian_mem : ∀ j,MemLp (H j) 2 (Measure.restrict ν (ball p r))
  force_mem : MemLp F 2 (Measure.restrict ν (ball p r))
  weak_tests : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p r→
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p r)) q (H j) φ (nativeHoferCRWeakAxis j)
  residual : ∀ᵐ z ∂(Measure.restrict ν (ball p r)),H 1 z-A z (H 0 z)=F z

theorem NativeHoferCRSharedWeakRow.nested {p : P} {r s : ℝ} (h : s≤r) {A : P→O}
    {q : P→W} {H : Fin 2→P→W} {F : P→W}
    (d : NativeHoferCRSharedWeakRow p r A q H F) : NativeHoferCRSharedWeakRow p s A q H F := by
  have hs := ball_subset_ball (x:=p) h
  have hm := Measure.restrict_mono_set ν hs
  exact ⟨d.value_mem.mono_measure hm,fun j=>(d.hessian_mem j).mono_measure hm,d.force_mem.mono_measure hm,
    fun j φ hc hφ=>native_hofer_CR_weak_test_nested_restriction ν hs q (H j) φ _ hφ
      (d.weak_tests j φ hc (hφ.trans hs)),
    ae_mono hm d.residual⟩

theorem native_hofer_CR_shared_ball_volume_square (p : P) (r : ℝ) (hr : 0≤r) :
    Measure.real ν (ball p r)=(2*r)^2 := by
  rcases p with ⟨x,y⟩
  rw [←ball_prod_same,measureReal_def,Measure.prod_prod,Real.volume_ball,Real.volume_ball,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤2*r),pow_two]

theorem native_hofer_CR_shared_energy_nonnegative (p : P) (r : ℝ) (q : P→W) :
    0≤nativeHoferCRSharedEnergy p r q :=
  integral_nonneg (fun _=>sq_nonneg _)

theorem native_hofer_CR_shared_energy_le_of_radius_le (p : P) {r b : ℝ} (hr : r≤b) (q : P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p b))) :
    nativeHoferCRSharedEnergy p r q≤nativeHoferCRSharedEnergy p b q :=
  setIntegral_mono_set (MemLp.integrable_norm_pow (p:=2) hq (by decide))
    (ae_of_all _ (fun _=>sq_nonneg _)) (ae_of_all _ (ball_subset_ball hr))

theorem native_hofer_CR_shared_energy_le_of_uniform_norm
    (p : P) (b M : ℝ) (hb : 0≤b) (q : P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p b))) (hBound : ∀ z∈ball p b,‖q z‖≤M) :
    nativeHoferCRSharedEnergy p b q≤(2*b)^2*M^2 := by
  let μ := (ν).restrict (ball p b)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=b)).ne
  have hInt : (∫ z,‖q z‖^2 ∂μ)≤∫ _ : P,M^2 ∂μ := by
    apply integral_mono_ae (MemLp.integrable_norm_pow (p:=2) hq (by decide)) (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=b))] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (hBound z hz) 2
  have hm : μ.real univ=(2*b)^2 := by
    simpa [μ,measureReal_def] using native_hofer_CR_shared_ball_volume_square p b hb
  rw [integral_const,smul_eq_mul,hm] at hInt
  exact hInt

theorem native_hofer_CR_shared_cutoff_budget_mono (m s t a : NNReal) {F F' Q Q' : ℝ}
    (hF : F≤F') (hQ : Q≤Q') : nativeHoferCRSharedCutoffBudget m s t a F Q≤
      nativeHoferCRSharedCutoffBudget m s t a F' Q' :=
  mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hF (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))) (by norm_num)

theorem native_hofer_CR_shared_cutoff_exists (p : P) (r b : ℝ) (hr : 0<r) (hrb : r<b) :
    ∃ (χ : P→ℝ) (m s t : NNReal),NativeHoferCRSharedCutoff p r b χ m s t := by
  let β := (r+b)/2
  have h₁ : r<β := by dsimp [β]; linarith
  have h₂ : β<b := by dsimp [β]; linarith
  let ψ : ContDiffBump p := ⟨r,β,hr,h₁⟩
  let χ := (ψ : P→ℝ)
  have hχ : ContDiff ℝ 1 χ := ψ.contDiff
  have hc : tsupport χ⊆ball p b := by rw [ψ.tsupport_eq]; exact closedBall_subset_ball h₂
  have hP : EqOn χ (fun _=>(1:ℝ)) (ball p r) :=
    fun _ hz=>ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
  let a := p.1-b
  let a' := p.1+b
  let c := p.2-b
  let d := p.2+b
  have hRect : nativeHoferCRClosedRectangle a a' c d=closedBall p b := by
    change Icc (p.1-b) (p.1+b)×ˢIcc (p.2-b) (p.2+b)=closedBall p b
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  obtain ⟨m,s,t,_A,hB⟩ := native_hofer_CR_fixed_compact_cutoff_operator_bounds
    (fun _ : P=>(0:O)) χ a a' c d hχ continuousOn_const
  refine ⟨χ,m,s,t,hr,hrb,hχ,hc,hP,fun z hz=>?_⟩
  obtain ⟨h₀,hs,ht,_⟩ := hB z (hRect.symm ▸ hz)
  exact ⟨h₀,hs,ht⟩

theorem native_hofer_CR_fixed_window_cutoff_row_energy
    (p : P) (ε r b : ℝ) (hb : b<ε) (A : P→O) (q : P→W) (H : Fin 2→P→W) (F : P→W)
    (hW : NativeHoferCRSharedWeakRow p ε A q H F)
    (hA : ContinuousOn A (closedBall p b))
    (hNear : ∀ z∈closedBall p b,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (χ : P→ℝ) (m s t a : NNReal) (hχ : NativeHoferCRSharedCutoff p r b χ m s t)
    (hBd : ∀ z∈closedBall p b,‖A z‖≤(a:ℝ)) :
    nativeHoferCRSharedEnergy p r (H 0)+nativeHoferCRSharedEnergy p r (H 1)≤
      nativeHoferCRSharedCutoffBudget m s t a (nativeHoferCRSharedEnergy p b F) (nativeHoferCRSharedEnergy p b q) := by
  let l := p.1-b
  let u := p.1+b
  let v := p.2-b
  let w := p.2+b
  let δ := (b+ε)/2
  have hδ : b<δ := by dsimp [δ]; linarith
  have hδε : δ<ε := by dsimp [δ]; linarith
  have hRect : nativeHoferCRClosedRectangle l u v w=closedBall p b := by
    change Icc (p.1-b) (p.1+b)×ˢIcc (p.2-b) (p.2+b)=closedBall p b
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hOpen : Ioo l u×ˢIoo v w=ball p b := by
    change Ioo (p.1-b) (p.1+b)×ˢIoo (p.2-b) (p.2+b)=ball p b
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hU : nativeHoferCRClosedRectangle l u v w⊆ball p δ := hRect.symm ▸ closedBall_subset_ball hδ
  have hA' : ContinuousOn A (nativeHoferCRClosedRectangle l u v w) := hRect.symm ▸ hA
  have hn : ∀ z∈nativeHoferCRClosedRectangle l u v w,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ) := hRect.symm ▸ hNear
  have hc : tsupport χ⊆Ioo l u×ˢIoo v w := hOpen.symm ▸ hχ.support
  have hE := native_hofer_CR_actual_weak_first_order_cutoff_limit p ε δ hδε A q H F l u v w
    hU hA' hn χ hχ.smooth hc hW.value_mem hW.hessian_mem hW.force_mem hW.weak_tests hW.residual
  have hSB : ball p r⊆nativeHoferCRTestRectangle l u v w :=
    ((ball_subset_ball hχ.buffered.le).trans (hOpen.symm ▸ subset_rfl)).trans
      (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  have hB : ∀ z∈nativeHoferCRClosedRectangle l u v w,‖χ z‖≤(m:ℝ) ∧ ‖fderiv ℝ χ z domainS‖≤(s:ℝ) ∧
      ‖fderiv ℝ χ z domainT‖≤(t:ℝ) ∧ ‖A z‖≤(a:ℝ) := by
    intro z hz
    have hh : z∈closedBall p b := hRect ▸ hz
    obtain ⟨h₀,h₁,h₂⟩ := hχ.bounds z hh
    exact ⟨h₀,h₁,h₂,hBd z hh⟩
  have hP := native_hofer_CR_true_weak_Hessian_quantitative_plateau l u v w A χ q (H 0) (H 1) F hE
    (ball p r) isOpen_ball hSB hχ.plateau m s t a hB
  have hR : nativeHoferCRRectMeasure l u v w=(ν).restrict (ball p b) := by
    unfold nativeHoferCRRectMeasure nativeHoferCRTestRectangle
    rw [←Measure.prod_restrict,←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc,
      Measure.prod_restrict,hOpen]
  unfold nativeHoferCRRectIntegral at hP
  rw [hR] at hP
  exact hP

#print axioms native_hofer_CR_shared_ball_volume_square
#print axioms native_hofer_CR_shared_energy_le_of_uniform_norm
#print axioms native_hofer_CR_shared_cutoff_exists
#print axioms native_hofer_CR_fixed_window_cutoff_row_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
