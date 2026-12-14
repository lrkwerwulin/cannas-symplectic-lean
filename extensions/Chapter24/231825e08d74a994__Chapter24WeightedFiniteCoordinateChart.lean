import CannasHarness.Chapter24WeightedActualProjectivization
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Cannas §24.5: a literal open chart on weighted projectivization is the orbit space of the
remaining complex coordinates by the actual finite root-of-unity action. Centered root branches
are used point by point; no global continuous root, orbifold atlas, or smoothness is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Topology
namespace CannasHarness.Chapter24WeightedFiniteCoordinateChart
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization

variable {n : ℕ}

/-- The remaining coordinates, in their original index set. -/
abbrev Transverse (i : Fin n) := {j : Fin n // j ≠ i} → ℂ

/-- The actual residual group of complex units preserving the equation z_i=1. -/
abbrev Residual (w : Fin n → ℕ) (i : Fin n) := rootsOfUnity (w i) ℂ

def residualScale (w : Fin n → ℕ) (i : Fin n) (g : Residual w i)
    (v : Transverse i) : Transverse i :=
  fun j ↦ ((g.val : ℂˣ) : ℂ) ^ w j.val * v j

@[reducible] def residualAction (w : Fin n → ℕ) (i : Fin n) :
    MulAction (Residual w i) (Transverse i) where
  smul := residualScale w i
  one_smul v := by
    funext j
    change (1 : ℂ)^w j.val * v j = v j
    simp
  mul_smul g h v := by
    funext j
    change (((g.val : ℂˣ) : ℂ) * ((h.val : ℂˣ) : ℂ)) ^ w j.val * v j =
      ((g.val : ℂˣ) : ℂ)^w j.val * (((h.val : ℂˣ) : ℂ)^w j.val * v j)
    rw [mul_pow,mul_assoc]

abbrev ResidualQuotient (w : Fin n → ℕ) (i : Fin n) := letI := residualAction w i
  Quotient (MulAction.orbitRel (Residual w i) (Transverse i))

def residualMk (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) : ResidualQuotient w i := by
  letI := residualAction w i
  exact Quotient.mk (MulAction.orbitRel (Residual w i) (Transverse i)) v

theorem residual_finite (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) : Finite (Residual w i) := by
  letI : NeZero (w i) := ⟨hi.ne'⟩
  infer_instance

/-- Reinstall the omitted coordinate as the literal complex number 1. -/
def sliceVector (i : Fin n) (v : Transverse i) : NonzeroVector n := by
  classical
  refine ⟨fun j ↦ if h : j = i then 1 else v ⟨j,h⟩, ?_⟩
  intro h
  have hz := congrFun h i
  simp at hz

@[simp] theorem sliceVector_pivot (i : Fin n) (v : Transverse i) :
    (sliceVector i v).val i = 1 := by
  classical
  simp [sliceVector]

@[simp] theorem sliceVector_transverse (i : Fin n) (v : Transverse i) (j : Fin n) (hj : j ≠ i) :
    (sliceVector i v).val j = v ⟨j,hj⟩ := by
  classical
  simp [sliceVector,hj]

theorem continuous_sliceVector (i : Fin n) : Continuous (sliceVector i) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst j
    simp; exact continuous_const
  · simp only [dif_neg hj]
    exact continuous_apply (⟨j,hj⟩ : {j : Fin n // j ≠ i})

/-- The actual open patch in the already established projectivization. -/
def coordinatePatch (w : Fin n → ℕ) (i : Fin n) : Set (ComplexProjectiveQuotient w) :=
  complexQuotientMk w '' {z : NonzeroVector n | z.val i ≠ 0}

private theorem projectiveMk_quotient (w : Fin n → ℕ) :
    IsQuotientMap (complexQuotientMk w) := by
  letI := complexNonzeroAction w
  exact isQuotientMap_quot_mk

theorem mem_coordinatePatch_mk_iff (w : Fin n → ℕ) (i : Fin n) (z : NonzeroVector n) :
    complexQuotientMk w z ∈ coordinatePatch w i ↔ z.val i ≠ 0 := by
  letI := complexNonzeroAction w
  constructor
  · rintro ⟨a,ha,he⟩
    have horb := Quotient.exact he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp horb)
    intro hz
    apply ha
    have h := congrArg (fun b : NonzeroVector n ↦ b.val i) hg
    change g.val^w i * z.val i = a.val i at h
    rw [hz,mul_zero] at h
    exact h.symm
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem coordinatePatch_isOpen (w : Fin n → ℕ) (i : Fin n) : IsOpen (coordinatePatch w i) := by
  apply ((projectiveMk_quotient w).isCoinducing.isOpen_preimage).mp
  have he : complexQuotientMk w ⁻¹' coordinatePatch w i = {z : NonzeroVector n | z.val i ≠ 0} := by
    ext z
    exact mem_coordinatePatch_mk_iff w i z
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem coordinatePatches_cover (w : Fin n → ℕ) :
    (⋃ i : Fin n, coordinatePatch w i) = univ := by
  letI := complexNonzeroAction w
  refine eq_univ_of_forall fun q ↦ ?_
  refine Quotient.inductionOn q fun z ↦ ?_
  have h : ∃ i : Fin n, z.val i ≠ 0 := by
    by_contra! h
    exact z.property (funext h)
  obtain ⟨i,hi⟩ := h
  exact mem_iUnion.mpr ⟨i,(mem_coordinatePatch_mk_iff w i z).mpr hi⟩

abbrev ChartDomain (w : Fin n → ℕ) (i : Fin n) :=
  {z : NonzeroVector n // complexQuotientMk w z ∈ coordinatePatch w i}

def chartProjection (w : Fin n → ℕ) (i : Fin n) :
    ChartDomain w i → coordinatePatch w i := (coordinatePatch w i).restrictPreimage (complexQuotientMk w)

theorem chartProjection_quotient (w : Fin n → ℕ) (i : Fin n) :
    IsQuotientMap (chartProjection w i) :=
  (projectiveMk_quotient w).restrictPreimage_isOpen (coordinatePatch_isOpen w i)

private theorem domain_ne_zero (w : Fin n → ℕ) (i : Fin n) (z : ChartDomain w i) :
    z.val.val i ≠ 0 := (mem_coordinatePatch_mk_iff w i z.val).mp z.property

def slicePoint (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) : coordinatePatch w i :=
  ⟨complexQuotientMk w (sliceVector i v), (mem_coordinatePatch_mk_iff w i _).2 (by simp)⟩

/-- Exact fiber comparison using actual weighted complex units: forcing the pivot
coordinate to stay at 1 is exactly the root-of-unity equation in the original group. -/
theorem slicePoint_eq_iff (w : Fin n → ℕ) (i : Fin n) (a b : Transverse i) :
    slicePoint w i a = slicePoint w i b ↔
      ∃ g : Residual w i, residualScale w i g b = a := by
  letI := complexNonzeroAction w
  constructor
  · intro h
    have he : complexQuotientMk w (sliceVector i a) = complexQuotientMk w (sliceVector i b) :=
      congrArg Subtype.val h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
    have hp := congrArg (fun z : NonzeroVector n ↦ z.val i) hg
    change g.val ^ w i * (sliceVector i b).val i = (sliceVector i a).val i at hp
    simp only [sliceVector_pivot,mul_one] at hp
    refine ⟨⟨g,(mem_rootsOfUnity' (w i) g).2 hp⟩, ?_⟩
    funext j
    have hep := congrArg (fun z : NonzeroVector n ↦ z.val j.val) hg
    change g.val ^ w j.val * (sliceVector i b).val j.val = (sliceVector i a).val j.val at hep
    change g.val ^ w j.val * b j = a j
    simpa only [sliceVector_transverse i _ j.val j.property] using hep
  · rintro ⟨g,hg⟩
    apply Subtype.ext
    apply Quotient.sound
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g.val, Subtype.ext ?_⟩)
    funext j
    change ((g.val : ℂˣ) : ℂ) ^ w j * (sliceVector i b).val j = (sliceVector i a).val j
    by_cases hj : j = i
    · subst j
      simpa only [sliceVector_pivot,mul_one] using (mem_rootsOfUnity' (w i) g.val).mp g.property
    · have h := congrFun hg (⟨j,hj⟩ : {j : Fin n // j ≠ i})
      change ((g.val : ℂˣ) : ℂ)^w j * b ⟨j,hj⟩ = a ⟨j,hj⟩ at h
      simpa only [sliceVector_transverse i _ j hj] using h

private theorem slicePoint_descends (w : Fin n → ℕ) (i : Fin n) (a b : Transverse i)
    (h : letI := residualAction w i; MulAction.orbitRel (Residual w i) (Transverse i) a b) :
    slicePoint w i a = slicePoint w i b := by
  change (∃ g : Residual w i, residualScale w i g b = a) at h
  exact (slicePoint_eq_iff w i a b).2 h

def residualToPatch (w : Fin n → ℕ) (i : Fin n) : ResidualQuotient w i → coordinatePatch w i := by
  letI := residualAction w i
  exact Quotient.lift (slicePoint w i) (slicePoint_descends w i)

theorem residualToPatch_continuous (w : Fin n → ℕ) (i : Fin n) :
    Continuous (residualToPatch w i) := by
  letI := residualAction w i
  exact (((projectiveMk_quotient w).continuous.comp (continuous_sliceVector i)).subtype_mk
    _).quotient_lift (slicePoint_descends w i)

theorem residualToPatch_injective (w : Fin n → ℕ) (i : Fin n) :
    Function.Injective (residualToPatch w i) := by
  letI := residualAction w i
  intro a b
  refine Quotient.inductionOn₂ a b fun u v h ↦ ?_
  apply Quotient.sound
  change ∃ g : Residual w i, residualScale w i g v = u
  exact (slicePoint_eq_iff w i u v).1 h

/-- Recenter the slit at the actual pivot coordinate a.  The same function has correct
k-th power for every nonzero input, but continuity is only used on its rotated slit. -/
def centeredRoot (k : ℕ) (a t : ℂ) : ℂ :=
  Complex.exp ((Complex.log a + Complex.log (t / a)) / (k : ℂ))

theorem centeredRoot_pow (k : ℕ) (hk : 0 < k) {a t : ℂ} (ha : a ≠ 0) (ht : t ≠ 0) :
    centeredRoot k a t ^ k = t := by
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [centeredRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hkc, Complex.exp_add,
    Complex.exp_log ha, Complex.exp_log (div_ne_zero ht ha)]
  rw [mul_comm a,div_mul_cancel₀ t ha]

theorem centeredRoot_continuousAt (k : ℕ) {a : ℂ} (ha : a ≠ 0) :
    ContinuousAt (centeredRoot k a) a := by
  have hdiv : Continuous (fun t : ℂ ↦ t / a) := by fun_prop
  have hs : a / a ∈ Complex.slitPlane := by simp [ha]
  exact Complex.continuous_exp.continuousAt.comp
    ((continuousAt_const.add (hdiv.continuousAt.clog hs)).div_const (k : ℂ))

/-- Actual normalized transverse coordinates, using a centered inverse root. -/
def normalizedTransverse (w : Fin n → ℕ) (i : Fin n) (a : ℂ) (z : ChartDomain w i) :
    Transverse i :=
  fun j ↦ (centeredRoot (w i) a (z.val.val i))⁻¹ ^ w j.val * z.val.val j.val

theorem normalizedTransverse_on_orbit (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i)
    {a : ℂ} (ha : a ≠ 0) (z : ChartDomain w i) :
    slicePoint w i (normalizedTransverse w i a z) = chartProjection w i z := by
  letI := complexNonzeroAction w
  let r := centeredRoot (w i) a (z.val.val i)
  have hr : r ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 r⁻¹ (inv_ne_zero hr)
  apply Subtype.ext
  apply Quotient.sound
  refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨u, Subtype.ext ?_⟩)
  funext j
  change r⁻¹ ^ w j * z.val.val j = (sliceVector i (normalizedTransverse w i a z)).val j
  by_cases hj : j = i
  · subst j
    rw [sliceVector_pivot, inv_pow, centeredRoot_pow (w i) hi ha (domain_ne_zero w i z)]
    exact inv_mul_cancel₀ (domain_ne_zero w i z)
  · rw [sliceVector_transverse i _ j hj]
    rfl

theorem normalizedTransverse_continuousAt (w : Fin n → ℕ) (i : Fin n) (z : ChartDomain w i) :
    ContinuousAt (normalizedTransverse w i (z.val.val i)) z := by
  have hcoord (j : Fin n) : Continuous (fun z : ChartDomain w i ↦ z.val.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hr : ContinuousAt (fun y : ChartDomain w i ↦ centeredRoot (w i) (z.val.val i) (y.val.val i)) z :=
    ContinuousAt.comp (f := fun y : ChartDomain w i ↦ y.val.val i) (x := z)
      (centeredRoot_continuousAt (w i) (domain_ne_zero w i z)) (hcoord i).continuousAt
  have hri := hr.inv₀ (Complex.exp_ne_zero _)
  exact continuousAt_pi.2 fun j ↦ (hri.pow (w j.val)).mul (hcoord j.val).continuousAt

theorem residualToPatch_surjective (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) :
    Function.Surjective (residualToPatch w i) := by
  intro q
  obtain ⟨z,hz⟩ := (chartProjection_quotient w i).surjective q
  exact ⟨residualMk w i (normalizedTransverse w i (z.val.val i) z),
    (normalizedTransverse_on_orbit w i hi (domain_ne_zero w i z) z).trans hz⟩

/-- The literal open subset is homeomorphic to the actual finite orbit quotient,
not merely bijective to it. The inverse is checked using a centered branch at each input. -/
def weightedCoordinateChart (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) :
    ResidualQuotient w i ≃ₜ coordinatePatch w i := by
  let e := Equiv.ofBijective (residualToPatch w i)
    ⟨residualToPatch_injective w i, residualToPatch_surjective w i hi⟩
  refine ⟨e,residualToPatch_continuous w i, (chartProjection_quotient w i).continuous_iff.2 ?_⟩
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have he : e.symm ∘ chartProjection w i =
      residualMk w i ∘ normalizedTransverse w i (z.val.val i) := by
    funext y
    apply e.injective
    exact (e.apply_symm_apply (chartProjection w i y)).trans
      (normalizedTransverse_on_orbit w i hi (domain_ne_zero w i z) y).symm
  change ContinuousAt (e.symm ∘ chartProjection w i) z
  rw [he]
  exact (show Continuous (residualMk w i) from continuous_quot_mk).continuousAt.comp
    (normalizedTransverse_continuousAt w i z)

theorem weightedCoordinateChart_on_representative (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i)
    (v : Transverse i) : weightedCoordinateChart w i hi (residualMk w i v) = slicePoint w i v := rfl

#print axioms residual_finite
#print axioms coordinatePatch_isOpen
#print axioms coordinatePatches_cover
#print axioms slicePoint_eq_iff
#print axioms centeredRoot_continuousAt
#print axioms normalizedTransverse_on_orbit
#print axioms weightedCoordinateChart
#print axioms weightedCoordinateChart_on_representative
end CannasHarness.Chapter24WeightedFiniteCoordinateChart
