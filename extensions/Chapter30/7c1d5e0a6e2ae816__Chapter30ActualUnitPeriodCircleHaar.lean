import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The real period-one exponential pushes each true half-open
unit interval onto normalized Haar on the original unit circle.
The exact period-cell proof requires no extra Fourier or quotient
measure imports and does not assume a normalization of phase. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseHaar
open Ch27ClosedLiftLattice

/-- The measure on the literal unit circle uses the Borel sets
of the existing inherited Circle topology. -/
scoped instance actualCircleMeasurableSpace : MeasurableSpace Circle := borel Circle
scoped instance actualCircleBorelSpace : BorelSpace Circle := ⟨rfl⟩

theorem actual_period_one_circle_continuous : Continuous periodOneCircle :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem actual_period_one_circle_add (x y : ℝ) :
    periodOneCircle (x+y)=periodOneCircle x*periodOneCircle y := by
  simp [periodOneCircle,mul_add]

theorem actual_period_one_circle_int (i : ℤ) : periodOneCircle (i:ℝ)=1 :=
  Circle.exp_two_pi_mul_int i

theorem actual_period_one_circle_exists_unit_rep (g : Circle) :
    ∃ u : ℝ,u∈Icc 0 1 ∧ periodOneCircle u=g := by
  obtain ⟨x,hx⟩ := periodOneCircle_surjective_open.1 g
  refine ⟨Int.fract x,⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩,?_⟩
  have he : Int.fract x + (⌊x⌋:ℝ)=x := Int.fract_add_floor x
  have h := actual_period_one_circle_add (Int.fract x) (⌊x⌋:ℝ)
  rw [he,hx,actual_period_one_circle_int,mul_one] at h
  exact h.symm

/-- Moving by one real turn leaves the original Borel target
condition invariant. Split the physical unit cell at 1−u and
translate its two pieces onto (u,1] and (0,u], respectively. -/
theorem actual_unit_interval_translate_periodic_mass (S : Set ℝ) (hS : MeasurableSet S)
    (hp : ∀ x : ℝ,x+1∈S ↔ x∈S) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    volume (((·+u) : ℝ→ℝ) ⁻¹' S ∩ Ioc (0:ℝ) 1) = volume (S ∩ Ioc (0:ℝ) 1) := by
  let T := ((·+u) : ℝ→ℝ) ⁻¹' S
  let A := S∩Ioc u 1
  let B := S∩Ioc 0 u
  let C := T∩Ioc 0 (1-u)
  let E := T∩Ioc (1-u) 1
  have hT : MeasurableSet T := (continuous_id.add continuous_const).measurable hS
  have hEq₁ : ((·+u) : ℝ→ℝ) ⁻¹' A=C := by
    ext x
    change x+u∈S ∧ (u<x+u ∧ x+u≤1) ↔ x+u∈S ∧ (0<x ∧ x≤1-u)
    constructor
    · rintro ⟨hx,hl,hr⟩
      exact ⟨hx,by linarith,by linarith⟩
    · rintro ⟨hx,hl,hr⟩
      exact ⟨hx,by linarith,by linarith⟩
  have hEq₂ : ((·+(u-1)) : ℝ→ℝ) ⁻¹' B=E := by
    ext x
    have h := hp (x+(u-1))
    have he : x+(u-1)+1=x+u := by ring
    rw [he] at h
    change x+(u-1)∈S ∧ (0<x+(u-1) ∧ x+(u-1)≤u) ↔
      x+u∈S ∧ (1-u<x ∧ x≤1)
    constructor
    · rintro ⟨hx,hl,hr⟩
      exact ⟨h.mpr hx,by linarith,by linarith⟩
    · rintro ⟨hx,hl,hr⟩
      exact ⟨h.mp hx,by linarith,by linarith⟩
  have hνC : volume C=volume A := by
    rw [←hEq₁,measure_preimage_add_right volume]
  have hνE : volume E=volume B := by
    rw [←hEq₂,measure_preimage_add_right volume]
  have hTcut : C∪E=T∩Ioc 0 1 := by
    dsimp [C,E]
    rw [←Set.inter_union_distrib_left,Ioc_union_Ioc_eq_Ioc (by linarith [hu.2]) (by linarith [hu.1])]
  have hScut : B∪A=S∩Ioc 0 1 := by
    dsimp [B,A]
    rw [←Set.inter_union_distrib_left,Ioc_union_Ioc_eq_Ioc hu.1 hu.2]
  have hCE : Disjoint C E := (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  have hBA : Disjoint B A := (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  change volume (T∩Ioc 0 1)=volume (S∩Ioc 0 1)
  rw [←hTcut,←hScut,measure_union hCE (hT.inter measurableSet_Ioc),
    measure_union hBA (hS.inter measurableSet_Ioc),hνC,hνE,add_comm]

def actualUnitPeriodCircleMeasure : Measure Circle :=
  Measure.map periodOneCircle (volume.restrict (Ioc (0:ℝ) 1))

instance actualUnitPeriodCircleMeasure_probability : IsProbabilityMeasure actualUnitPeriodCircleMeasure := by
  constructor
  rw [actualUnitPeriodCircleMeasure,
    Measure.map_apply actual_period_one_circle_continuous.measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
  norm_num

instance actualUnitPeriodCircleMeasure_leftInvariant :
    IsMulLeftInvariant actualUnitPeriodCircleMeasure := by
  constructor
  intro g
  obtain ⟨u,hu,hug⟩ := actual_period_one_circle_exists_unit_rep g
  unfold actualUnitPeriodCircleMeasure
  have hm := actual_period_one_circle_continuous.measurable
  have hL : Measurable (fun k : Circle=>g*k) := (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map hL hm]
  ext B hB
  let S := periodOneCircle ⁻¹' B
  have hp (x : ℝ) : x+1 ∈ S ↔ x ∈ S := by
    have he : periodOneCircle 1=1 := by simpa using actual_period_one_circle_int 1
    change periodOneCircle (x+1)∈B ↔ periodOneCircle x∈B
    rw [actual_period_one_circle_add,he,mul_one]
  have he : ((fun k : Circle=>g*k) ∘ periodOneCircle) ⁻¹' B = ((·+u) : ℝ→ℝ) ⁻¹' S := by
    ext x
    change g*periodOneCircle x∈B ↔ periodOneCircle (x+u)∈B
    rw [actual_period_one_circle_add,hug,mul_comm]
  rw [Measure.map_apply (hL.comp hm) hB,Measure.map_apply hm hB,
    Measure.restrict_apply ((hL.comp hm) hB),Measure.restrict_apply (hm hB),he]
  exact actual_unit_interval_translate_periodic_mass S (hm hB) hp u hu

instance actualUnitPeriodCircleMeasure_haar : IsHaarMeasure actualUnitPeriodCircleMeasure :=
  isHaarMeasure_of_isCompact_nonempty_interior actualUnitPeriodCircleMeasure univ
    isCompact_univ (by simp) (by simp) (by simp)

theorem actual_unit_period_circle_eq_probability_haar :
    actualUnitPeriodCircleMeasure=haarMeasure (⊤ : PositiveCompacts Circle) := by
  letI : IsProbabilityMeasure (haarMeasure (⊤ : PositiveCompacts Circle)) := ⟨haarMeasure_self⟩
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem actual_unit_period_circle_shifted_cell (t : ℝ) :
    Measure.map periodOneCircle (volume.restrict (Ioc t (t+1))) = actualUnitPeriodCircleMeasure := by
  let J : Set ℝ := Ioc t (t+1)
  let T : ℝ→ℝ := (·+t)
  have ht : Measurable T := (continuous_id.add continuous_const).measurable
  have hP : T ⁻¹' J=Ioc (0:ℝ) 1 := by
    ext x
    change (t<x+t ∧ x+t≤t+1) ↔ 0<x ∧ x≤1
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith,by linarith⟩
  have hV : Measure.map T (volume.restrict (Ioc (0:ℝ) 1))=volume.restrict J := by
    rw [←hP,←Measure.restrict_map ht measurableSet_Ioc,map_add_right_eq_self]
  have hEq : periodOneCircle ∘ T = (periodOneCircle t * ·) ∘ periodOneCircle := by
    funext x
    change periodOneCircle (x+t)=periodOneCircle t*periodOneCircle x
    rw [actual_period_one_circle_add,mul_comm]
  have hL : Measurable (fun z : Circle=>periodOneCircle t*z) :=
    (continuous_const.mul continuous_id).measurable
  change Measure.map periodOneCircle (volume.restrict J)=_
  rw [←hV,Measure.map_map actual_period_one_circle_continuous.measurable ht,hEq,
    ←Measure.map_map hL actual_period_one_circle_continuous.measurable]
  exact map_mul_left_eq_self (μ:=actualUnitPeriodCircleMeasure) (periodOneCircle t)

#print axioms actual_period_one_circle_exists_unit_rep
#print axioms actual_unit_interval_translate_periodic_mass
#print axioms actualUnitPeriodCircleMeasure_probability
#print axioms actualUnitPeriodCircleMeasure_leftInvariant
#print axioms actualUnitPeriodCircleMeasure_haar
#print axioms actual_unit_period_circle_eq_probability_haar
#print axioms actual_unit_period_circle_shifted_cell
end CannasHarness.Smooth.Ch30ActualPhaseHaar
