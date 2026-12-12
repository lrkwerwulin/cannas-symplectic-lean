import CannasHarness.Chapter28SmoothAxisDivision
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace CannasHarness.Chapter28CollapsedBoundaryPhase
open CannasHarness.Chapter28SmoothAxisDivision

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (F : X × ℂ → ℂ) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (U×ˢ{z : ℂ | ‖z‖<r}))
  (hnorm : ∀x∈U,∀z : ℂ,‖z‖<r→‖F (x,z)‖=‖z‖)
local notation "W" => U×ˢIoo (-r) r

/-- Restrict the actual native complex coordinate to the real slice. -/
def complexRealAxisSlice (z : X × ℝ) : ℂ := F (z.1,(z.2:ℂ))
local notation "f" => complexRealAxisSlice F
local notation "A" => axisDerivativeAverage f

include hF in
theorem complexRealAxisSlice_contDiffOn : ContDiffOn ℝ ∞ f W := by
  let C : X × ℝ → X × ℂ := fun z↦(z.1,(z.2:ℂ))
  have hc : ContDiff ℝ ∞ C := contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact hF.comp hc.contDiffOn (fun z hz↦⟨hz.1,by
    simpa only [Set.mem_setOf_eq,Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr hz.2⟩)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hr hnorm in
theorem complexRealAxisSlice_zero (x : X) (hx : x∈U) : f (x,0)=0 := by
  apply norm_eq_zero.mp
  exact (hnorm x hx (0:ℂ) (by simpa only [norm_zero] using hr)).trans norm_zero

include hU hF hnorm in
theorem complexRealAxisQuotient_norm_pos (x : X) (hx : x∈U) (s : ℝ)
    (hs : s∈Ioo (-r) r) (hs0 : s≠0) : ‖A (x,s)‖=1 := by
  have hr0 : 0<r := (abs_nonneg s).trans_lt (abs_lt.mpr hs)
  have h := axisDerivativeAverage_factor f U hU r
    (complexRealAxisSlice_contDiffOn F U r hF) (complexRealAxisSlice_zero F U r hr0 hnorm) (x,s) ⟨hx,hs⟩
  have hh := congrArg norm h
  have hR : ‖(s:ℂ)‖<r := by simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr hs
  change ‖F (x,(s:ℂ))‖=‖s•A (x,s)‖ at hh
  simp only [hnorm x hx (s:ℂ) hR,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hh
  exact mul_left_cancel₀ (abs_ne_zero.mpr hs0) (hh.symm.trans (mul_one _).symm)

include hU hr hF hnorm in
/-- At the collapsed coordinate the actual quotient has unit radius
by continuity from positive REAL radii, not by assigning a phase at zero. -/
theorem complexRealAxisQuotient_norm (x : X) (hx : x∈U) (s : ℝ) (hs : s∈Ioo (-r) r) :
    ‖A (x,s)‖=1 := by
  by_cases hs0 : s=0
  · subst s
    let g : ℝ→ℝ := fun s↦‖A (x,s)‖
    have hA := axisDerivativeAverage_contDiffOn f U hU r (complexRealAxisSlice_contDiffOn F U r hF)
    have hW : IsOpen W := hU.prod isOpen_Ioo
    have hz : (x,(0:ℝ))∈W := ⟨hx,⟨neg_lt_zero.mpr hr,hr⟩⟩
    have hG : ContinuousAt g 0 :=
      ((hA.continuousOn.continuousAt (hW.mem_nhds hz)).comp
        (continuous_const.prodMk continuous_id).continuousAt).norm
    have hcl : (0:ℝ)∈closure (Ioo (0:ℝ) r) := by
      rw [closure_Ioo hr.ne]
      exact ⟨le_rfl,hr.le⟩
    have ht : MapsTo g (Ioo (0:ℝ) r) ({(1:ℝ)} : Set ℝ) := by
      intro t ht
      apply mem_singleton_iff.mpr
      exact complexRealAxisQuotient_norm_pos F U hU r hF hnorm x hx t
        ⟨(neg_lt_zero.mpr hr).trans ht.1,ht.2⟩ ht.1.ne'
    have h := hG.continuousWithinAt.mem_closure hcl ht
    simpa only [isClosed_singleton.closure_eq,mem_singleton_iff,g] using h
  · exact complexRealAxisQuotient_norm_pos F U hU r hF hnorm x hx s hs hs0

/-- Literal parameter domain for the positive squared radius, including
the actual lower boundary rho=0. -/
def collapsedRadiusDomain : Set (X × ℝ) := U×ˢIco 0 (r^2)
local notation "RD" => collapsedRadiusDomain U r

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hr in
theorem collapsedRadiusDomain_to_real_axis : MapsTo (fun z : X × ℝ↦(z.1,Real.sqrt z.2)) RD W := by
  intro z hz
  exact ⟨hz.1,⟨(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _),(Real.sqrt_lt' hr).mpr hz.2.2⟩⟩

/-- Actual Circle phase over the whole squared-radius domain, including
the collapsed boundary. Pointwise construction uses an integral, no
choice of a continuous angle. -/
def actualCollapsedBoundaryPhase (z : RD) : Circle :=
  ⟨A (z.val.1,Real.sqrt z.val.2),mem_sphere_zero_iff_norm.mpr
    (complexRealAxisQuotient_norm F U hU r hr hF hnorm z.val.1 z.property.1 (Real.sqrt z.val.2)
      ((collapsedRadiusDomain_to_real_axis U r hr) z.property).2)⟩
local notation "phase" => actualCollapsedBoundaryPhase F U hU r hr hF hnorm

/-- Joint genuine continuity INCLUDING the collapsed boundary. This
does not assert ambient smooth extension in the squared-radius variable. -/
theorem actualCollapsedBoundaryPhase_continuous : Continuous phase := by
  apply Continuous.subtype_mk
  have ha := (axisDerivativeAverage_contDiffOn f U hU r (complexRealAxisSlice_contDiffOn F U r hF)).continuousOn
  let c : RD → X × ℝ := fun z↦(z.val.1,Real.sqrt z.val.2)
  have hc : Continuous c :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (Real.continuous_sqrt.comp (continuous_snd.comp continuous_subtype_val))
  exact ha.comp_continuous hc (fun z↦(collapsedRadiusDomain_to_real_axis U r hr) z.property)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hr in
theorem actualSquaredRadiusPoint_mem (x : X) (hx : x∈U) (z : ℂ) (hz : ‖z‖<r) :
    (x,‖z‖^2)∈RD := by
  exact ⟨hx,⟨sq_nonneg _, by nlinarith [mul_pos (sub_pos.mpr hz) (add_pos_of_pos_of_nonneg hr (norm_nonneg z))]⟩⟩

/-- Actual reconstruction for a literal Circle-equivariant radius
preserving map, INCLUDING the collapsed coordinate. The coefficient
is an honest continuous function only of the squared-radius base. -/
theorem actualCollapsedBoundaryPhase_reconstruct
    (heq : ∀x∈U,∀z : ℂ,‖z‖<r→∀t : Circle,F (x,(t:ℂ)*z)=(t:ℂ)*F (x,z))
    (x : X) (hx : x∈U) (z : ℂ) (hz : ‖z‖<r) :
    F (x,z)=(phase ⟨(x,‖z‖^2),actualSquaredRadiusPoint_mem U r hr x hx z hz⟩ : ℂ)*z := by
  let t : Circle := Circle.exp (Complex.arg z)
  have ht : (t:ℂ)*(‖z‖:ℂ)=z := by
    dsimp only [t]
    rw [Circle.coe_exp,mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hrZ : ‖(‖z‖:ℂ)‖<r := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz
  have hR : ‖z‖∈Ioo (-r) r := ⟨(neg_lt_zero.mpr hr).trans_le (norm_nonneg z),hz⟩
  have hf : F (x,(‖z‖:ℂ))=(‖z‖:ℂ)*A (x,‖z‖) := by
    exact axisDerivativeAverage_factor f U hU r (complexRealAxisSlice_contDiffOn F U r hF)
      (complexRealAxisSlice_zero F U r hr hnorm) (x,‖z‖) ⟨hx,hR⟩
  have hp : (phase ⟨(x,‖z‖^2),actualSquaredRadiusPoint_mem U r hr x hx z hz⟩ : ℂ)=A (x,‖z‖) := by
    change A (x,Real.sqrt (‖z‖^2))=_
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z)]
  rw [hp]
  calc
    F (x,z)=F (x,(t:ℂ)*(‖z‖:ℂ)) := by rw [ht]
    _=(t:ℂ)*F (x,(‖z‖:ℂ)) := heq x hx _ hrZ t
    _=A (x,‖z‖)*((t:ℂ)*(‖z‖:ℂ)) := by rw [hf];ring
    _=A (x,‖z‖)*z := congrArg (fun w : ℂ↦A (x,‖z‖)*w) ht
end CannasHarness.Chapter28CollapsedBoundaryPhase
