import CannasHarness.Chapter11HoferNativeBishopAngleStieltjesDistribution
import CannasHarness.Chapter11HoferNativeBishopLocalWeakMeasureAtom

/-! From genuine distribution convergence to weak tests on the same
sequence. A finite angular grid avoids the actual countable jump set of
the constructed Stieltjes function; no further measure sequence is chosen. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28500000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

private theorem native_hofer_grid_of_continuity_points
    (D : StieltjesFunction ℝ) (δ : ℝ) (hδ : 0<δ) :
    ∃ (m : ℕ) (a : ℕ→ℝ),Monotone a ∧ a 0<0 ∧ 1<a m ∧
      (∀ i≤m,a i∈Icc (-1:ℝ) 2 ∧ ContinuousAt D (a i)) ∧
      ∀ i,a (i+1)-a i<δ := by
  let h := fun n : ℕ=>(1:ℝ)/((n:ℝ)+1)
  have hH : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (hH.eventually (Iio_mem_nhds hδ))
  let d := h k
  have hd₀ : 0<d := by dsimp [d,h]; positivity
  have hd₁ : d≤1 := by
    dsimp [d,h]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hdδ : d<δ := hk k le_rfl
  let S := ⋃ n : ℕ,(fun x : ℝ=>x+(n:ℝ)*d) ⁻¹' {y|¬ ContinuousAt D y}
  have hBad : {y : ℝ|¬ ContinuousAt D y}.Countable := D.mono.countable_not_continuousAt
  have hS : S.Countable := countable_iUnion fun n=>hBad.preimage
    (fun x y he=>add_right_cancel he)
  obtain ⟨c,hc,hOutside⟩ : ∃ c∈Ioo (-d) (0:ℝ),c∉S := by
    by_contra! H
    have hNull : (volume : Measure ℝ) (Ioo (-d) (0:ℝ))=0 :=
      measure_mono_null H (hS.measure_zero volume)
    rw [Real.volume_Ioo] at hNull
    exact (ENNReal.ofReal_pos.mpr (show 0<0- -d by linarith)).ne' hNull
  let m := 2*(k+1)
  let a := fun i : ℕ=>c+(i:ℝ)*d
  have ha : Monotone a := by
    intro i j hij
    have hC : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
    exact add_le_add (le_refl c) (mul_le_mul_of_nonneg_right hC hd₀.le)
  have h0 : a 0=c := by simp [a]
  have hm : a m=c+2 := by
    dsimp [m,a,d,h]
    push_cast
    field_simp
  refine ⟨m,a,ha,by rw [h0]; exact hc.2,by rw [hm]; linarith [hc.1],?_,?_⟩
  · intro i hi
    have hCont : ContinuousAt D (a i) := by
      by_contra H
      exact hOutside (mem_iUnion.mpr ⟨i,H⟩)
    exact ⟨⟨(show (-1:ℝ)≤a 0 by rw [h0]; linarith [hc.1]).trans (ha (Nat.zero_le i)),
      (ha hi).trans (by rw [hm]; linarith [hc.2])⟩,hCont⟩
  · intro i
    have hh : a (i+1)-a i=d := by dsimp [a]; push_cast; ring
    rwa [hh]

private theorem native_hofer_integral_partition_sum
    (ξ : Measure ℝ) (f : ℝ→ℝ) (hf : Integrable f ξ)
    (a : ℕ→ℝ) (hm : Monotone a) (m : ℕ) :
    (∫ t in Ioc (a 0) (a m),f t ∂ξ)=
      ∑ i∈Finset.range m,∫ t in Ioc (a i) (a (i+1)),f t ∂ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,←ih,
      ←Ioc_union_Ioc_eq_Ioc (hm (Nat.zero_le m)) (hm (Nat.le_succ m)),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf.integrableOn hf.integrableOn]

private theorem native_hofer_integral_grid_error
    (ξ : Measure ℝ) [IsFiniteMeasure ξ] (f : ℝ→ℝ) (hf : Integrable f ξ)
    (a : ℕ→ℝ) (ha : Monotone a) (m : ℕ)
    (hFull : ξ (Ioc (a 0) (a m))ᶜ=0) (η : ℝ)
    (hLoc : ∀ i<m,∀ x∈Ioc (a i) (a (i+1)),|f x-f (a i)|≤η) :
    |(∫ t,f t ∂ξ)-(∑ i∈Finset.range m,f (a i)*ξ.real (Ioc (a i) (a (i+1))))|
      ≤η*ξ.real univ := by
  let w := fun i=>Ioc (a i) (a (i+1))
  have hRest : ξ.restrict (Ioc (a 0) (a m))=ξ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hFull)
  have hInt : (∫ t,f t ∂ξ)=∑ i∈Finset.range m,∫ t in w i,f t ∂ξ := by
    rw [←native_hofer_integral_partition_sum ξ f hf a ha m,hRest]
  have hw : (∑ i∈Finset.range m,ξ.real (w i))=ξ.real univ := by
    have H := (native_hofer_integral_partition_sum ξ (fun _=>(1:ℝ))
      (integrable_const 1) a ha m).symm
    simpa only [w,setIntegral_const,integral_const,smul_eq_mul,mul_one,hRest,measureReal_def,
      Measure.restrict_apply MeasurableSet.univ,univ_inter] using H
  have hErr (i : ℕ) (hi : i∈Finset.range m) :
      |(∫ t in w i,f t ∂ξ)-f (a i)*ξ.real (w i)|≤η*ξ.real (w i) := by
    let g := fun t=>f t-f (a i)
    have hgi : IntegrableOn g (w i) ξ := (hf.sub (integrable_const (f (a i)))).integrableOn
    have hEq : (∫ t in w i,g t ∂ξ) = (∫ t in w i,f t ∂ξ)-f (a i)*ξ.real (w i) := by
      rw [show (∫ t in w i,g t ∂ξ)=
        (∫ t in w i,f t ∂ξ)-(∫ _ in w i,f (a i) ∂ξ) from
          integral_sub hf.integrableOn (integrable_const _).integrableOn,
        setIntegral_const,smul_eq_mul,mul_comm (ξ.real (w i))]
    rw [←hEq]
    have hNorm := norm_integral_le_integral_norm (μ:=ξ.restrict (w i)) g
    have hBound := setIntegral_mono_on hgi.norm (integrable_const η).integrableOn
      (show MeasurableSet (w i) from measurableSet_Ioc)
      (fun x hx=>by simpa only [Real.norm_eq_abs,g] using hLoc i (Finset.mem_range.mp hi) x hx)
    have H := hNorm.trans hBound
    simpa only [Real.norm_eq_abs,setIntegral_const,smul_eq_mul,mul_comm (ξ.real (w i))] using H
  rw [hInt,←Finset.sum_sub_distrib]
  calc
    _≤∑ i∈Finset.range m,|(∫ t in w i,f t ∂ξ)-f (a i)*ξ.real (w i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ i∈Finset.range m,η*ξ.real (w i) := Finset.sum_le_sum hErr
    _=_ := by rw [←Finset.mul_sum,hw]

private theorem native_hofer_Ioc_measure_real_difference
    (ξ : Measure ℝ) [IsFiniteMeasure ξ] {a b : ℝ} (h : a≤b) :
    ξ.real (Ioc a b)=ξ.real (Iic b)-ξ.real (Iic a) := by
  rw [←Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]

theorem native_hofer_Stieltjes_distribution_same_sequence_weak_tests
    (μ : ℕ→Measure ℝ) (D : StieltjesFunction ℝ) (C : ℝ) (hC : 0≤C)
    (hMass : ∀ n,μ n univ≤ENNReal.ofReal C)
    (hSupp : ∀ n,μ n (Icc (0:ℝ) 1)ᶜ=0)
    (hBound : ∀ x,0≤D x ∧ D x≤C)
    (hLeft : ∀ x<0,D x=0) (hRight : ∀ x≥1,D x=D 1)
    (hTot : D.measure univ=ENNReal.ofReal (D 1))
    (hIic : ∀ x,D.measure (Iic x)=ENNReal.ofReal (D x))
    (hDist : ∀ x,ContinuousAt D x→Tendsto (fun n=>(μ n).real (Iic x)) atTop (𝓝 (D x))) :
    nativeHoferCircleActionWeakLimit μ D.measure := by
  let ν := D.measure
  have hν : ν univ≤ENNReal.ofReal C := hTot.le.trans (ENNReal.ofReal_le_ofReal (hBound 1).2)
  have hμF (n : ℕ) : IsFiniteMeasure (μ n) := ⟨(hMass n).trans_lt ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  intro f hf h0 h1
  have hI (ξ : Measure ℝ) [IsFiniteMeasure ξ] : Integrable f ξ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (h0 x)]
      exact h1 x)
  have hB (ξ : Measure ℝ) (h : ξ univ≤ENNReal.ofReal C) : ξ.real univ≤C := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hR (x : ℝ) : ν.real (Iic x)=D x := by
    rw [measureReal_def,hIic x,ENNReal.toReal_ofReal (hBound x).1]
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_ 
  let η := ε/(4*(C+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hSmall : η*C≤ε/4 := by
    have hD : 0<C+1 := by linarith
    have hr : C/(C+1)≤1 := (div_le_iff₀ hD).mpr (by linarith)
    calc
      η*C=(ε/4)*(C/(C+1)) := by dsimp [η]; field_simp [hD.ne']
      _≤ε/4 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (by positivity : 0≤ε/4)
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (hf.continuousOn : ContinuousOn f (Icc (-1:ℝ) 2))
  obtain ⟨δ,hδ,hNe⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  obtain ⟨m,a,ha,haL,haR,hEnds,hMesh⟩ := native_hofer_grid_of_continuity_points D δ hδ
  let w := fun i=>Ioc (a i) (a (i+1))
  let Ψ := fun ξ : Measure ℝ=>∑ i∈Finset.range m,f (a i)*ξ.real (w i)
  have hμS (n : ℕ) : μ n (Ioc (a 0) (a m))ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr (fun _ hx=>⟨haL.trans_le hx.1,hx.2.trans haR.le⟩))
      (hSupp n)
  have hνS : ν (Ioc (a 0) (a m))ᶜ=0 := by
    have h := D.measure_Ioc (a 0) (a m)
    rw [hRight (a m) haR.le,hLeft (a 0) haL,sub_zero,←hTot] at h
    rw [measure_compl measurableSet_Ioc (measure_ne_top ν _),h,tsub_self]
  have hOsc (i : ℕ) (hi : i<m) (x : ℝ) (hx : x∈w i) : |f x-f (a i)|≤η := by
    have hA := (hEnds i hi.le).1
    have hB' := (hEnds (i+1) hi).1
    have hX : x∈Icc (-1:ℝ) 2 := ⟨hA.1.trans hx.1.le,hx.2.trans hB'.2⟩
    have hDist' : dist x (a i)<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hMesh i,hx.2]
    have H := hNe x hX (a i) hA hDist'
    rw [Real.dist_eq] at H
    exact H.le
  have hμE (n : ℕ) : |(∫ t,f t ∂(μ n))-Ψ (μ n)|≤ε/4 := by
    letI := hμF n
    exact (native_hofer_integral_grid_error (μ n) f (hI _) a ha m (hμS n) η hOsc).trans
      ((mul_le_mul_of_nonneg_left (hB _ (hMass n)) hη.le).trans hSmall)
  have hνE : |(∫ t,f t ∂ν)-Ψ ν|≤ε/4 :=
    (native_hofer_integral_grid_error ν f (hI _) a ha m hνS η hOsc).trans
      ((mul_le_mul_of_nonneg_left (hB _ hν) hη.le).trans hSmall)
  have hW (i : ℕ) (hi : i<m) : Tendsto (fun n=>(μ n).real (w i)) atTop (𝓝 (ν.real (w i))) := by
    have hOrd : a i≤a (i+1) := ha (Nat.le_succ i)
    have hEq (n : ℕ) : (μ n).real (w i)=(μ n).real (Iic (a (i+1)))-(μ n).real (Iic (a i)) := by
      letI := hμF n
      exact native_hofer_Ioc_measure_real_difference (μ n) hOrd
    rw [show ν.real (w i)=ν.real (Iic (a (i+1)))-ν.real (Iic (a i)) from
      native_hofer_Ioc_measure_real_difference ν hOrd,hR,hR]
    exact ((hDist _ (hEnds (i+1) hi).2).sub (hDist _ (hEnds i hi.le).2)).congr
      (fun n=>(hEq n).symm)
  have hL : Tendsto (fun n=>Ψ (μ n)) atTop (𝓝 (Ψ ν)) :=
    tendsto_finsetSum _ (fun i hi=>(hW i (Finset.mem_range.mp hi)).const_mul (f (a i)))
  filter_upwards [Metric.tendsto_nhds.mp hL (ε/4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hQ : |(∫ t,f t ∂(μ n))-(∫ t,f t ∂ν)|≤
      |(∫ t,f t ∂(μ n))-Ψ (μ n)|+|Ψ (μ n)-Ψ ν|+|(∫ t,f t ∂ν)-Ψ ν| := by
    let a := ∫ t,f t ∂(μ n)
    let b := Ψ (μ n)
    let c := Ψ ν
    let d := ∫ t,f t ∂ν
    calc
      |a-d|≤|a-b|+|b-d| := abs_sub_le a b d
      _≤|a-b|+(|b-c|+|c-d|) := add_le_add (le_refl _) (abs_sub_le b c d)
      _=_ := by rw [abs_sub_comm c d]; ring
  linarith [hQ,hμE n,hνE]

#print axioms native_hofer_Stieltjes_distribution_same_sequence_weak_tests
end CannasHarness.Smooth.Ch11HoferNativeBubble

