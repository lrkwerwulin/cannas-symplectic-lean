import CannasHarness.Chapter28FiniteComplexRealSlice
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteRadiusAxisParity
open CannasHarness.Chapter28FiniteSquaredRadiusDerivative
open CannasHarness.Chapter28FiniteComplexRealSlice

variable {ι X : Type}

def finiteComplexSquaredRadius (p : ComplexRadiusProduct ι X) : RadiusProduct ι X :=
  (p.1,fun i ↦ ‖p.2 i‖^2)

theorem finiteComplexSquaredRadius_mem (U : Set X) (r : ℝ) (hr : 0<r)
    (p : ComplexRadiusProduct ι X) (hp : p∈finiteComplexDiskBox U r) :
    finiteComplexSquaredRadius p∈finiteHalfSquaredRadiusBox U r := by
  refine ⟨hp.1,?_⟩
  intro j hj
  have hq := hp.2 j hj
  change ‖p.2 j‖<r at hq
  change ‖p.2 j‖^2 ∈ Ico (0:ℝ) (r^2)
  exact ⟨sq_nonneg _,by nlinarith [mul_pos (sub_pos.mpr hq) (add_pos_of_pos_of_nonneg hr (norm_nonneg (p.2 j)))]⟩

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : ComplexRadiusProduct ι X → (ι→ℂ)) (U : Set X) (r : ℝ)
  (hU : IsOpen U) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (finiteComplexDiskBox (ι:=ι) U r))
  (hN : ∀p∈finiteComplexDiskBox (ι:=ι) U r,∀i : ι,‖F p i‖=‖p.2 i‖)
  (hEq : ∀p∈finiteComplexDiskBox (ι:=ι) U r,∀t : ι→Circle,
    F (p.1,finiteCircleRotate t p.2)=finiteCircleRotate t (F p))
local notation "Y" => RadiusProduct ι X
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r
local notation "D" => finiteHalfSquaredRadiusBox (ι:=ι) U r
local notation "A" => finiteComplexPhaseCoefficient F

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hN in
theorem finiteComplexRealSlice_zero_on_own_axis (i : ι) (z : Y) (hz : z∈W) (h0 : z.2 i=0) :
    finiteComplexRealSlice F i z=0 := by
  apply norm_eq_zero.mp
  change ‖F (finiteComplexRealEmbed z) i‖=0
  rw [hN (finiteComplexRealEmbed z) (finiteComplexRealEmbed_mem U r z hz) i]
  change ‖(z.2 i : ℂ)‖=0
  rw [h0,Complex.ofReal_zero,norm_zero]

include hU hF hN in
theorem finiteComplexPhaseAxisAverage_unit_nonzero (i : ι) (z : Y) (hz : z∈W) (h0 : z.2 i≠0) :
    ‖finiteAxisAverage (finiteComplexRealSlice F i) i z‖=1 := by
  have hf := finiteComplexRealSlice_contDiffOn F U r hF i
  have hh := finiteAxisAverage_factor (finiteComplexRealSlice F i) U hU r hf i
    (finiteComplexRealSlice_zero_on_own_axis F U r hN i) z hz
  have h := congrArg norm hh
  have hn := hN (finiteComplexRealEmbed z) (finiteComplexRealEmbed_mem U r z hz) i
  change ‖finiteComplexRealSlice F i z‖=‖(z.2 i:ℂ)‖ at hn
  rw [hn,Complex.norm_real,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs] at h
  exact mul_left_cancel₀ (abs_ne_zero.mpr h0) (h.symm.trans (mul_one _).symm)

include hU hr hF hN in
/-- Modulus one on every intersection of collapsed faces; recover the
actual value by varying only the selected real coordinate. -/
theorem finiteComplexPhaseAxisAverage_unit (i : ι) (z : Y) (hz : z∈W) :
    ‖finiteAxisAverage (finiteComplexRealSlice F i) i z‖=1 := by
  by_cases h0 : z.2 i=0
  · let c : ℝ→Y := fun t ↦ (z.1,Function.update z.2 i t)
    have hc : Continuous c := by
      apply continuous_const.prodMk
      apply continuous_pi
      intro j
      by_cases h : j=i
      · subst j
        have he : (fun t : ℝ ↦ Function.update z.2 i t i)=(id : ℝ→ℝ) :=
          funext (fun t ↦ Function.update_self i t z.2)
        change Continuous (fun t : ℝ ↦ Function.update z.2 i t i)
        rw [he]
        exact continuous_id
      · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℝ ↦ z.2 j))
    have hc0 : c 0=z := by
      apply Prod.ext
      · rfl
      · funext j
        by_cases h : j=i
        · subst j
          show Function.update z.2 i 0 i=z.2 i
          rw [Function.update_self,h0]
        · exact Function.update_of_ne h 0 z.2
    have hW := finiteSignedRadiusBox_isOpen (ι:=ι) U hU r
    have hQ := finiteAxisAverage_contDiffOn (finiteComplexRealSlice F i) U hU r
      (finiteComplexRealSlice_contDiffOn F U r hF i) i
    let g : ℝ→ℝ := fun t ↦ ‖finiteAxisAverage (finiteComplexRealSlice F i) i (c t)‖
    have hg : ContinuousAt g 0 :=
      ((hQ.continuousOn.continuousAt (hW.mem_nhds (hc0.symm ▸ hz))).comp hc.continuousAt).norm
    have hcl : (0:ℝ) ∈ closure (Ioo (0:ℝ) r) := by
      rw [closure_Ioo hr.ne]
      exact ⟨le_rfl,hr.le⟩
    have ht : MapsTo g (Ioo (0:ℝ) r) ({(1:ℝ)} : Set ℝ) := by
      intro t ht
      have hm : c t∈W := by
        refine ⟨hz.1,?_⟩
        intro j hj
        change Function.update z.2 i t j∈Ioo (-r) r
        by_cases hj' : j=i
        · subst j
          rw [Function.update_self]
          exact ⟨(neg_lt_zero.mpr hr).trans ht.1,ht.2⟩
        · rw [Function.update_of_ne hj']
          exact hz.2 j hj
      have ht0 : (c t).2 i≠0 := by
        change Function.update z.2 i t i≠0
        rw [Function.update_self]
        exact ht.1.ne'
      exact mem_singleton_iff.mpr (finiteComplexPhaseAxisAverage_unit_nonzero F U r hU hF hN i (c t) hm ht0)
    have ha := hg.continuousWithinAt.mem_closure hcl ht
    simpa only [isClosed_singleton.closure_eq,mem_singleton_iff,g,hc0] using ha
  · exact finiteComplexPhaseAxisAverage_unit_nonzero F U r hU hF hN i z hz h0

include hU hr hF hN in
theorem finiteComplexPhaseCoefficient_unit (z : Y) (hz : z∈D) (i : ι) : ‖A z i‖=1 :=
  finiteComplexPhaseAxisAverage_unit F U r hU hr hF hN i (finiteSignedSqrt z)
    (finiteSignedSqrt_mapsTo U r hr hz)

include hU hr hF hN in
/-- A literal pointwise map into the genuine product of unit circles. -/
def finiteActualCirclePhase (z : D) (i : ι) : Circle :=
  ⟨A z.val i,mem_sphere_zero_iff_norm.mpr
    (finiteComplexPhaseCoefficient_unit F U r hU hr hF hN z.val z.property i)⟩

include hU hr hF hN in
theorem finiteActualCirclePhase_coe (z : D) (i : ι) :
    (finiteActualCirclePhase F U r hU hr hF hN z i : ℂ)=A z.val i := rfl

include hU hr hF hN hEq in
theorem finiteActualCirclePhase_continuous :
    Continuous (finiteActualCirclePhase F U r hU hr hF hN) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  have hA := ((contDiffOn_pi.mp (finiteComplexPhaseCoefficient_smooth F U r hF hEq hU hr)) i).continuousOn
  exact hA.comp_continuous continuous_subtype_val (fun z ↦ z.property)

include hU hr hF hN hEq in
/-- Actual smooth phase reconstruction for the full genuine coordinate
torus, on every radius stratum and including their intersections. -/
theorem finiteComplexPhaseCoefficient_reconstruct (p : ComplexRadiusProduct ι X)
    (hp : p∈finiteComplexDiskBox U r) (i : ι) :
    F p i=A (finiteComplexSquaredRadius p) i * p.2 i := by
  let s : Y := (p.1,fun j ↦ ‖p.2 j‖)
  have hs : s∈W := by
    refine ⟨hp.1,?_⟩
    intro j hj
    exact ⟨(neg_lt_zero.mpr hr).trans_le (norm_nonneg _),hp.2 j hj⟩
  have hS : finiteSignedSqrt (finiteComplexSquaredRadius p)=s := by
    apply Prod.ext
    · rfl
    · funext j
      change Real.sqrt (‖p.2 j‖^2)=‖p.2 j‖
      rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  let t : ι→Circle := fun j ↦ Circle.exp (Complex.arg (p.2 j))
  have ht (j : ι) : (t j : ℂ)*(‖p.2 j‖:ℂ)=p.2 j := by
    dsimp only [t]
    rw [Circle.coe_exp,mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (p.2 j)
  have hPe : (p.1,finiteCircleRotate t (finiteComplexRealEmbed s).2)=p := by
    apply Prod.ext
    · rfl
    · funext j
      exact ht j
  have hEqI := congrFun (hEq (finiteComplexRealEmbed s)
    (finiteComplexRealEmbed_mem U r s hs) t) i
  change F (p.1,finiteCircleRotate t (finiteComplexRealEmbed s).2) i=
    (t i:ℂ)*F (finiteComplexRealEmbed s) i at hEqI
  rw [hPe] at hEqI
  let b := finiteAxisAverage (finiteComplexRealSlice F i) i s
  have hb : F (finiteComplexRealEmbed s) i=(‖p.2 i‖:ℂ)*b :=
    finiteAxisAverage_factor (finiteComplexRealSlice F i) U hU r
      (finiteComplexRealSlice_contDiffOn F U r hF i) i
      (finiteComplexRealSlice_zero_on_own_axis F U r hN i) s hs
  have hB : A (finiteComplexSquaredRadius p) i=b := by
    change finiteAxisAverage (finiteComplexRealSlice F i) i
      (finiteSignedSqrt (finiteComplexSquaredRadius p))=b
    rw [hS]
  rw [hB,hEqI,hb]
  calc
    (t i:ℂ)*((‖p.2 i‖:ℂ)*b)=b*((t i:ℂ)*(‖p.2 i‖:ℂ)) := by ring
    _=b*p.2 i := congrArg (b*·) (ht i)

include hU hr hF hN hEq in
theorem finiteActualEquivariantBoundaryPhase_within_smooth :
    ∃ a : Y→(ι→ℂ), ContDiffOn ℝ ∞ a D ∧
      (∀z∈D,∀i : ι,‖a z i‖=1) ∧
      ∀p∈finiteComplexDiskBox U r,∀i : ι,F p i=a (finiteComplexSquaredRadius p) i*p.2 i :=
  ⟨A,finiteComplexPhaseCoefficient_smooth F U r hF hEq hU hr,
    finiteComplexPhaseCoefficient_unit F U r hU hr hF hN,
    finiteComplexPhaseCoefficient_reconstruct F U r hU hr hF hN hEq⟩
end CannasHarness.Chapter28FiniteComplexBoundaryPhase
