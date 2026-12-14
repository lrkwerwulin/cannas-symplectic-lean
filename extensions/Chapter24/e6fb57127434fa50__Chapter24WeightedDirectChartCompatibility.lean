import CannasHarness.Chapter24WeightedFiniteCoordinateChart
import CannasHarness.Chapter24WeightedRealSliceQuotient

/-! Direct compatibility of the actual real positive-pivot and complex affine charts in
Cannas §24.5. Normalize the *positive* pivot by its positive weighted real root and
identify the actual residual radian group with the actual complex root subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Topology

namespace CannasHarness.Chapter24WeightedDirectChartCompatibility
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization
  Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient

variable {n : ℕ}

def positiveRoot (k : ℕ) (a : ℝ) : ℝ := Real.exp (Real.log a / (k : ℝ))

theorem positiveRoot_pos (k : ℕ) (a : ℝ) : 0 < positiveRoot k a := Real.exp_pos _

theorem positiveRoot_pow (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    positiveRoot k a ^ k = a := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [positiveRoot,← Real.exp_nat_mul,mul_comm (k : ℝ),div_mul_cancel₀ _ hkR,Real.exp_log ha]

theorem positiveRoot_pow_eq_self (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    positiveRoot k (r ^ k) = r :=
  (pow_left_inj₀ (positiveRoot_pos k (r^k)).le hr.le hk.ne').mp
    (positiveRoot_pow k hk (pow_pos hr k))

theorem positiveRoot_continuousAt (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (positiveRoot k) a :=
  Real.continuous_exp.continuousAt.comp ((Real.continuousAt_log ha.ne').div_const _)

private theorem phase_zero : circlePhase (0 : Radian) = 1 := by
  rw [show (0 : Radian) = ((0 : ℝ) : Radian) from rfl,circlePhase_cast]
  simp

private theorem phase_product (g h : Radian) :
    circlePhase (g+h) = circlePhase g*circlePhase h := by
  refine QuotientAddGroup.induction_on g fun t ↦ ?_
  refine QuotientAddGroup.induction_on h fun s ↦ ?_
  change circlePhase ((t : Radian)+(s : Radian)) = circlePhase (t : Radian)*circlePhase (s : Radian)
  rw [← AddCircle.coe_add,circlePhase_cast,circlePhase_cast,circlePhase_cast,
    Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem phase_one_iff (t : Radian) : circlePhase t = 1 ↔ t = 0 := by
  refine QuotientAddGroup.induction_on t fun r ↦ ?_
  rw [circlePhase_cast,Complex.exp_eq_one_iff,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he := congrArg Complex.im hk
    simpa [Complex.mul_I_im,← mul_assoc,zsmul_eq_mul,Complex.mul_re] using he.symm
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [← hk,zsmul_eq_mul]
    push_cast
    ring

theorem phaseNat (k : ℕ) (g : Radian) : circlePhase (k • g) = circlePhase g ^ k := by
  refine QuotientAddGroup.induction_on g fun t ↦ ?_
  change circlePhase (k • (t : Radian)) = circlePhase (t : Radian)^k
  rw [← AddCircle.coe_nsmul,circlePhase_cast,circlePhase_cast,nsmul_eq_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

def unitPhase : RadianGroup →* ℂˣ where
  toFun g := Units.mk0 (circlePhase (Multiplicative.toAdd g))
    (by intro h; have hn := norm_circlePhase (Multiplicative.toAdd g); rw [h,norm_zero] at hn; exact zero_ne_one hn)
  map_one' := by
    apply Units.ext
    exact phase_zero
  map_mul' g h := by
    apply Units.ext
    exact phase_product (Multiplicative.toAdd g) (Multiplicative.toAdd h)

theorem unitPhase_injective : Function.Injective unitPhase := by
  intro a b hab
  have hmap : unitPhase (a*b⁻¹) = 1 := by
    rw [map_mul,map_inv,hab,mul_inv_cancel]
  have hp : circlePhase (Multiplicative.toAdd (a*b⁻¹)) = 1 := congrArg Units.val hmap
  have h : a*b⁻¹ = 1 := congrArg Multiplicative.ofAdd ((phase_one_iff _).mp hp)
  calc
    a = (a*b⁻¹)*b := by rw [mul_assoc,inv_mul_cancel,mul_one]
    _ = b := by rw [h,one_mul]

theorem unitPhase_radianPower (k : ℕ) (g : RadianGroup) :
    unitPhase (radianPower k g) = unitPhase g ^ k := by
  apply Units.ext
  exact phaseNat k (Multiplicative.toAdd g)

/-- Exact map from the residual subgroup of the real radian circle into
the roots-of-unity subgroup of actual complex units. -/
def residualPhaseHom (w : Fin n → ℕ) (i : Fin n) : RealResidual w i →* Residual w i where
  toFun g := ⟨unitPhase g.val,(mem_rootsOfUnity _ _).mpr (by
    rw [← unitPhase_radianPower]
    have hg : radianPower (w i) g.val = 1 := MonoidHom.mem_ker.mp g.property
    rw [hg,map_one])⟩
  map_one' := by
    apply Subtype.ext
    exact map_one unitPhase
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul unitPhase g.val h.val

theorem residualPhaseHom_bijective (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) :
    Function.Bijective (residualPhaseHom w i) := by
  constructor
  · intro a b h
    exact Subtype.ext (unitPhase_injective (congrArg Subtype.val h))
  · intro u
    have huP : (u.val : ℂˣ) ^ w i = 1 := (mem_rootsOfUnity _ _).mp u.property
    have huN : ‖(u.val : ℂ)‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hi.ne').mp
      have e : (u.val : ℂ)^w i = 1 := congrArg Units.val huP
      rw [← norm_pow,e,norm_one,one_pow]
    let g : RadianGroup := Multiplicative.ofAdd (Complex.arg (u.val : ℂ) : Radian)
    have hu : unitPhase g = u.val := by
      apply Units.ext
      change circlePhase (Complex.arg (u.val : ℂ) : Radian) = (u.val : ℂ)
      rw [circlePhase_cast]
      have he := Complex.norm_mul_exp_arg_mul_I (u.val : ℂ)
      simpa [huN] using he
    have hg : g ∈ RealResidual w i := by
      apply MonoidHom.mem_ker.mpr
      apply unitPhase_injective
      change unitPhase (radianPower (w i) g) = unitPhase 1
      rw [unitPhase_radianPower,hu,huP,map_one]
    exact ⟨⟨g,hg⟩,Subtype.ext hu⟩

def actualResidualPhaseEquiv (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) :
    RealResidual w i ≃* Residual w i :=
  MulEquiv.ofBijective (residualPhaseHom w i) (residualPhaseHom_bijective w i hi)

private theorem slice_pivot_from_real (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (s : PivotSlice w i ξ) : s.val.val i = ((s.val.val i).re : ℂ) := by
  obtain ⟨r,_,hr⟩ := s.property
  rw [hr,Complex.ofReal_re]

private theorem slice_pivot_re_pos (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (s : PivotSlice w i ξ) : 0 < (s.val.val i).re := by
  obtain ⟨r,hr,he⟩ := s.property
  rwa [he,Complex.ofReal_re]

/-- Take the positive real weighted root of the actual pivot and dilate back
to pivot one; no complex branch enters the formula. -/
def realSliceToAffine (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (s : PivotSlice w i ξ) : Transverse i :=
  fun j ↦ ((↑((positiveRoot (w i) (s.val.val i).re)⁻¹) : ℂ)^w j.val)*s.val.val j.val

def affineRadius (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (v : Transverse i) : ℝ :=
  positiveRadius w hw (fixedLevelInput ξ hξ (sliceVector i v))

def affineToRealSlice (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (v : Transverse i) : PivotSlice w i ξ := by
  let r := affineRadius w hw i ξ hξ v
  have hr : 0 < r := (positiveRadius_spec w hw (fixedLevelInput ξ hξ (sliceVector i v))).1
  refine ⟨normalizeToLevel w hw ξ hξ (sliceVector i v),r ^ w i,pow_pos hr _,?_⟩
  change (r : ℂ)^w i * (sliceVector i v).val i = ((r ^ w i : ℝ) : ℂ)
  rw [sliceVector_pivot,mul_one,Complex.ofReal_pow]

theorem affineToRealSlice_continuous (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) : Continuous (affineToRealSlice w hw i ξ hξ) :=
  ((normalizeToLevel_continuous w hw ξ hξ).comp (continuous_sliceVector i)).subtype_mk _

theorem realSliceToAffine_continuous (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    Continuous (realSliceToAffine w i ξ) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ continuousAt_pi.2 fun j ↦ ?_
  have hcoord (k : Fin n) : Continuous (fun s : PivotSlice w i ξ ↦ s.val.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hre : Continuous (fun s : PivotSlice w i ξ ↦ (s.val.val i).re) :=
    Complex.continuous_re.comp (hcoord i)
  have hroot : ContinuousAt (fun s : PivotSlice w i ξ ↦ positiveRoot (w i) (s.val.val i).re) s :=
    ContinuousAt.comp (f := fun x : PivotSlice w i ξ ↦ (x.val.val i).re) (x := s)
      (positiveRoot_continuousAt (w i) (slice_pivot_re_pos w i ξ s)) hre.continuousAt
  have hinv := hroot.inv₀ (positiveRoot_pos (w i) (s.val.val i).re).ne'
  have hc := Complex.continuous_ofReal.continuousAt.comp hinv
  exact (hc.pow (w j.val)).mul (hcoord j.val).continuousAt

theorem realToAffine_after_affineToReal (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (v : Transverse i) :
    realSliceToAffine w i ξ (affineToRealSlice w hw i ξ hξ v) = v := by
  let r := affineRadius w hw i ξ hξ v
  let s := affineToRealSlice w hw i ξ hξ v
  have hr : 0 < r := (positiveRadius_spec w hw (fixedLevelInput ξ hξ (sliceVector i v))).1
  have hp : s.val.val i = ((r ^ w i : ℝ) : ℂ) := by
    change (r : ℂ)^w i * (sliceVector i v).val i = _
    rw [sliceVector_pivot,mul_one,Complex.ofReal_pow]
  have hroot : positiveRoot (w i) (s.val.val i).re = r := by
    rw [hp,Complex.ofReal_re,positiveRoot_pow_eq_self (w i) (hw i) hr]
  funext j
  have hx : s.val.val j.val = (r : ℂ)^w j.val * v j := by
    change (r : ℂ)^w j.val * (sliceVector i v).val j.val = _
    rw [sliceVector_transverse i v j.val j.property]
  change ((↑((positiveRoot (w i) (s.val.val i).re)⁻¹) : ℂ)^w j.val)*s.val.val j.val = _
  rw [hroot,hx,← mul_assoc,← mul_pow,Complex.ofReal_inv,inv_mul_cancel₀
    (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'),one_pow,one_mul]

theorem affineToReal_after_realToAffine (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (s : PivotSlice w i ξ) :
    affineToRealSlice w hw i ξ hξ (realSliceToAffine w i ξ s) = s := by
  let r := positiveRoot (w i) (s.val.val i).re
  let v := realSliceToAffine w i ξ s
  let p := fixedLevelInput ξ hξ (sliceVector i v)
  have hr : 0 < r := positiveRoot_pos _ _
  have hs : radialScale w r p.val.2 = s.val.val := by
    funext j
    change (r : ℂ)^w j * (sliceVector i v).val j = s.val.val j
    by_cases h : j = i
    · subst j
      rw [sliceVector_pivot,mul_one,← Complex.ofReal_pow,
        show r^(w i) = (s.val.val i).re from positiveRoot_pow (w i) (hw i) (slice_pivot_re_pos w i ξ s),
        ← slice_pivot_from_real w i ξ s]
    · rw [sliceVector_transverse i v j h]
      change (r : ℂ)^w j * ((↑(r⁻¹) : ℂ)^w j * s.val.val j) = _
      rw [← mul_assoc,← mul_pow,Complex.ofReal_inv,mul_inv_cancel₀
        (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'),one_pow,one_mul]
  have hs' : momentValue w (radialScale w r p.val.2) = p.val.1 := by
    rw [hs]
    exact s.val.property
  have he := radius_eq_of_spec w hw p hr hs'
  apply Subtype.ext
  apply Subtype.ext
  change radialScale w (positiveRadius w hw p) p.val.2 = _
  rw [← he,hs]

/-- Explicit mutually inverse maps on the actual carriers before quotienting. -/
def affineRealSliceHomeomorph (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) : Transverse i ≃ₜ PivotSlice w i ξ :=
  ⟨⟨affineToRealSlice w hw i ξ hξ,realSliceToAffine w i ξ,
      realToAffine_after_affineToReal w hw i ξ hξ,affineToReal_after_realToAffine w hw i ξ hξ⟩,
    affineToRealSlice_continuous w hw i ξ hξ,realSliceToAffine_continuous w i ξ⟩

theorem realSliceToAffine_equivariant (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (g : RealResidual w i) (s : PivotSlice w i ξ) :
    realSliceToAffine w i ξ (residualMotion w i ξ hi g s) =
      residualScale w i (actualResidualPhaseEquiv w i hi g) (realSliceToAffine w i ξ s) := by
  let y := residualMotion w i ξ hi g s
  have h := residualMotion_original w i ξ hi g s
  have hg : radianPower (w i) g.val = 1 := MonoidHom.mem_ker.mp g.property
  have hp : circlePhase (w i • Multiplicative.toAdd g.val) = 1 := by
    have he := congrArg unitPhase hg
    rw [map_one] at he
    exact congrArg Units.val he
  have hpiv : y.val.val i = s.val.val i := by
    have he := congrFun h i
    change y.val.val i = circlePhase (w i • Multiplicative.toAdd g.val)*s.val.val i at he
    rwa [hp,one_mul] at he
  funext j
  have hcoord := congrFun h j.val
  change y.val.val j.val = circlePhase (w j.val • Multiplicative.toAdd g.val)*s.val.val j.val at hcoord
  change ((↑((positiveRoot (w i) (y.val.val i).re)⁻¹) : ℂ)^w j.val)*y.val.val j.val =
    circlePhase (Multiplicative.toAdd g.val)^w j.val *
      (((↑((positiveRoot (w i) (s.val.val i).re)⁻¹) : ℂ)^w j.val)*s.val.val j.val)
  rw [hcoord,hpiv,phaseNat]
  ring

theorem affineToRealSlice_equivariant (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (g : RealResidual w i) (v : Transverse i) :
    affineToRealSlice w hw i ξ hξ (residualScale w i (actualResidualPhaseEquiv w i (hw i) g) v) =
      residualMotion w i ξ (hw i) g (affineToRealSlice w hw i ξ hξ v) := by
  apply (affineRealSliceHomeomorph w hw i ξ hξ).symm.injective
  change realSliceToAffine w i ξ (affineToRealSlice w hw i ξ hξ _) =
    realSliceToAffine w i ξ (residualMotion w i ξ (hw i) g (affineToRealSlice w hw i ξ hξ v))
  rw [realToAffine_after_affineToReal, realSliceToAffine_equivariant,realToAffine_after_affineToReal]

private theorem affineDescends (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (a b : Transverse i)
    (h : letI := residualAction w i; MulAction.orbitRel (Residual w i) (Transverse i) a b) :
    sliceQuotientMk w i ξ (hw i) (affineToRealSlice w hw i ξ hξ a) =
      sliceQuotientMk w i ξ (hw i) (affineToRealSlice w hw i ξ hξ b) := by
  change (∃ k : Residual w i, residualScale w i k b = a) at h
  obtain ⟨k,hk⟩ := h
  let e := actualResidualPhaseEquiv w i (hw i)
  let g := e.symm k
  have he : actualResidualPhaseEquiv w i (hw i) g = k := e.apply_symm_apply k
  have ho := affineToRealSlice_equivariant w hw i ξ hξ g b
  rw [he,hk] at ho
  apply Quotient.sound
  change ∃ g : RealResidual w i, residualMotion w i ξ (hw i) g (affineToRealSlice w hw i ξ hξ b) =
    affineToRealSlice w hw i ξ hξ a
  exact ⟨g,ho.symm⟩

private theorem realDescends (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (a b : PivotSlice w i ξ)
    (h : letI := residualSliceAction w i ξ (hw i)
         MulAction.orbitRel (RealResidual w i) (PivotSlice w i ξ) a b) :
    residualMk w i (realSliceToAffine w i ξ a) = residualMk w i (realSliceToAffine w i ξ b) := by
  change (∃ g : RealResidual w i, residualMotion w i ξ (hw i) g b = a) at h
  obtain ⟨g,hg⟩ := h
  have he := realSliceToAffine_equivariant w i ξ (hw i) g b
  rw [hg] at he
  apply Quotient.sound
  change ∃ k : Residual w i, residualScale w i k (realSliceToAffine w i ξ b) = realSliceToAffine w i ξ a
  exact ⟨actualResidualPhaseEquiv w i (hw i) g,he.symm⟩

def affineQuotientToReal (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) : ResidualQuotient w i → SliceQuotient w i ξ (hw i) := by
  letI := residualAction w i
  exact Quotient.lift (fun v ↦ sliceQuotientMk w i ξ (hw i) (affineToRealSlice w hw i ξ hξ v))
    (affineDescends w hw i ξ hξ)

def realQuotientToAffine (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) : SliceQuotient w i ξ (hw i) → ResidualQuotient w i := by
  letI := residualSliceAction w i ξ (hw i)
  exact Quotient.lift (fun s ↦ residualMk w i (realSliceToAffine w i ξ s))
    (realDescends w hw i ξ)

/-- Quotient the explicit equivariant maps, rather than merely composing the two
already verified quotient charts. -/
def affineRealQuotientHomeomorph (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) : ResidualQuotient w i ≃ₜ SliceQuotient w i ξ (hw i) := by
  refine ⟨⟨affineQuotientToReal w hw i ξ hξ,realQuotientToAffine w hw i ξ,?_ ,?_⟩,?_ ,?_⟩
  · intro q
    refine Quotient.inductionOn q fun v ↦ ?_
    exact congrArg (residualMk w i) (realToAffine_after_affineToReal w hw i ξ hξ v)
  · intro q
    refine Quotient.inductionOn q fun s ↦ ?_
    exact congrArg (sliceQuotientMk w i ξ (hw i)) (affineToReal_after_realToAffine w hw i ξ hξ s)
  · exact ((show Continuous (sliceQuotientMk w i ξ (hw i)) from continuous_quot_mk).comp
      (affineToRealSlice_continuous w hw i ξ hξ)).quotient_lift (affineDescends w hw i ξ hξ)
  · exact ((show Continuous (residualMk w i) from continuous_quot_mk).comp
      (realSliceToAffine_continuous w i ξ)).quotient_lift (realDescends w hw i ξ)

/-- The directly constructed local comparison gives the original global comparison
on the actual coordinate-open charts, as checked on their true representatives. -/
theorem direct_local_chart_square (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n)
    (ξ : ℝ) (hξ : ξ < 0) (q : ResidualQuotient w i) :
    (realSliceQuotientChart w i ξ (hw i) (affineRealQuotientHomeomorph w hw i ξ hξ q)).val =
      weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ
        ((weightedCoordinateChart w i (hw i) q).val) := by
  refine Quotient.inductionOn q fun v ↦ ?_
  change circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ (sliceVector i v)) =
    weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ
      (complexQuotientMk w (sliceVector i v))
  exact (weightedProjectivization_homeomorph_on_representative w hw ξ hξ (sliceVector i v)).symm

#print axioms positiveRoot_pow
#print axioms unitPhase_injective
#print axioms actualResidualPhaseEquiv
#print axioms affineRealSliceHomeomorph
#print axioms realSliceToAffine_equivariant
#print axioms affineToRealSlice_equivariant
#print axioms affineRealQuotientHomeomorph
#print axioms direct_local_chart_square
end CannasHarness.Chapter24WeightedDirectChartCompatibility
