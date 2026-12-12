import CannasHarness.Chapter11HoferNativeReflectedCRLpTwoRepresentative

/-! The actual two source axes and four real target coordinates of
the reflected curve. Product Bochner integrability and Lp(2) use
the stock product norm, not an auxiliary Euclidean target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

def nativeHoferCRWeakAxis (i : Fin 2) : P := ![domainS,domainT] i

theorem native_hofer_CR_weak_axis_scope (i : Fin 2) :
    nativeHoferCRWeakAxis i=domainS∨nativeHoferCRWeakAxis i=domainT := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

def nativeHoferCRWeakTargetCoordinate (k : Fin 4) : W→L[ℝ]ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P P),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P P),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P P),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P P)] k

theorem native_hofer_CR_weak_target_projection_le_one (k : Fin 4) :
    ‖nativeHoferCRWeakTargetCoordinate k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  fin_cases k
  · change ‖x.1.1‖≤‖x‖
    exact (le_max_left ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left ‖x.1‖ ‖x.2‖)
  · change ‖x.1.2‖≤‖x‖
    exact (le_max_right ‖x.1.1‖ ‖x.1.2‖).trans (le_max_left ‖x.1‖ ‖x.2‖)
  · change ‖x.2.1‖≤‖x‖
    exact (le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖)
  · change ‖x.2.2‖≤‖x‖
    exact (le_max_right ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖)

theorem native_hofer_CR_weak_target_projection_ext {x y : W}
    (h : ∀ k : Fin 4,nativeHoferCRWeakTargetCoordinate k x=nativeHoferCRWeakTargetCoordinate k y) : x=y :=
  Prod.ext (Prod.ext (h 0) (h 1)) (Prod.ext (h 2) (h 3))

def nativeHoferCRWeakAssembledVector (g : Fin 4→P→ℝ) (z : P) : W :=
  ((g 0 z,g 1 z),(g 2 z,g 3 z))

theorem native_hofer_CR_weak_projection_assembled
    (g : Fin 4→P→ℝ) (k : Fin 4) (z : P) :
    nativeHoferCRWeakTargetCoordinate k (nativeHoferCRWeakAssembledVector g z)=g k z := by
  fin_cases k <;> rfl

private theorem native_hofer_CR_weak_memLp_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure P) {u : P→E} {v : P→F}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : MemLp (fun z=>(u z,v z)) 2 μ := by
  have hM : MemLp (fun z=>‖u z‖+‖v z‖) 2 μ := hu.norm.add hv.norm
  have hMeas : AEStronglyMeasurable (fun z=>(u z,v z)) μ :=
    hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable
  exact hM.mono' hMeas (Eventually.of_forall fun z=>max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

theorem native_hofer_CR_weak_assembled_memLp
    (μ : Measure P) (g : Fin 4→P→ℝ) (hg : ∀ k,MemLp (g k) 2 μ) :
    MemLp (nativeHoferCRWeakAssembledVector g) 2 μ :=
  native_hofer_CR_weak_memLp_prod μ
    (native_hofer_CR_weak_memLp_prod μ (hg 0) (hg 1))
    (native_hofer_CR_weak_memLp_prod μ (hg 2) (hg 3))

theorem native_hofer_CR_weak_assembled_smul_integrable
    (μ : Measure P) (g : Fin 4→P→ℝ) (φ : P→ℝ)
    (hg : ∀ k,Integrable (fun z=>g k z*φ z) μ) :
    Integrable (fun z=>φ z • nativeHoferCRWeakAssembledVector g z) μ := by
  have h (k : Fin 4) : Integrable (fun z=>φ z*g k z) μ := by
    simpa only [mul_comm] using hg k
  exact ((h 0).prodMk (h 1)).prodMk ((h 2).prodMk (h 3))

theorem native_hofer_CR_rectangle_vector_integrable
    {E : Type*} [NormedAddCommGroup E]
    (a b c d : ℝ) (g : P→E) (hg : ContinuousOn g (nativeHoferCRClosedRectangle a b c d)) :
    Integrable g (nativeHoferCRRectMeasure a b c d) := by
  have h : IntegrableOn g (nativeHoferCRClosedRectangle a b c d) ((volume : Measure ℝ).prod volume) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set (native_hofer_CR_rectangle_subset_closed a b c d)

theorem native_hofer_CR_rectangle_vector_memLp_two
    {E : Type*} [NormedAddCommGroup E]
    (a b c d : ℝ) (g : P→E) (hg : ContinuousOn g (nativeHoferCRClosedRectangle a b c d)) :
    MemLp g 2 (nativeHoferCRRectMeasure a b c d) := by
  let μ := nativeHoferCRRectMeasure a b c d
  have hi := native_hofer_CR_rectangle_vector_integrable a b c d g hg
  have hSq : Integrable (fun z=>‖g z‖^2) μ :=
    native_hofer_CR_rectangle_vector_integrable a b c d _ (hg.norm.pow 2)
  have hh : MemLp (fun z=>‖g z‖^((2:ℝ≥0∞).toReal)) ((2:ℝ≥0∞)/2) μ := by
    have he : (2:ℝ≥0∞).toReal=2 := by norm_num
    have hp : ((2:ℝ≥0∞)/2)=1 := ENNReal.div_self (by norm_num) (by simp)
    rw [he,hp]
    simpa only [Real.rpow_two] using (memLp_one_iff_integrable.mpr hSq)
  exact (memLp_norm_rpow_iff hi.aestronglyMeasurable (p:=(2:ℝ≥0∞)) (q:=(2:ℝ≥0∞))
    (by norm_num) (by simp)).mp hh

#print axioms native_hofer_CR_weak_target_projection_le_one
#print axioms native_hofer_CR_weak_projection_assembled
#print axioms native_hofer_CR_weak_assembled_memLp
#print axioms native_hofer_CR_rectangle_vector_memLp_two
end CannasHarness.Smooth.Ch11HoferNativeBoundary
