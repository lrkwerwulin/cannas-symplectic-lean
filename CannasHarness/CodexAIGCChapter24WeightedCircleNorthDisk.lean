import CannasHarness.CodexAIGCChapter24WeightedCircleOrbitTopology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The north open set of Cannas §24.5, pp. 149–150: the actual weighted
orbit space is locally the positive gauge disk modulo kth-root rotations. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

abbrev NorthInvariant (k : ℕ) (ξ : ℝ) :=
  {v : weightedInvariantRange k ξ // v.val.1 < -2 * ξ}

def circleRoots (k : ℕ) : Subgroup Circle where
  carrier := {g | g ^ k = 1}
  one_mem' := one_pow _
  mul_mem' := by intro a b ha hb; change (a * b) ^ k = 1; rw [mul_pow,ha,hb,mul_one]
  inv_mem' := by intro a ha; change a⁻¹ ^ k = 1; rw [inv_pow,ha,inv_one]

instance sliceRootAction (k : ℕ) (ξ : ℝ) : MulAction (circleRoots k) (SliceDisk ξ) where
  smul g w := ⟨((g.val : ℂ) * w.val), by simpa only [map_mul,Circle.normSq_coe,one_mul] using w.property⟩
  one_smul w := Subtype.ext (by change (1 : ℂ) * w.val = w.val; simp)
  mul_smul g h w := Subtype.ext (by
    change (((g.val * h.val : Circle) : ℂ) * w.val) = (g.val : ℂ) * ((h.val : ℂ) * w.val)
    rw [Circle.coe_mul,mul_assoc])

private def northFormula (k : ℕ) (ξ : ℝ) (w : ℂ) : ℝ × ℂ :=
  (Complex.normSq w, (sliceRadius k ξ w : ℂ) * (starRingEnd ℂ w)^k)

private theorem northFormula_continuous (k : ℕ) (ξ : ℝ) :
    Continuous (northFormula k ξ) := by
  have hr : Continuous (sliceRadius k ξ) :=
    (continuous_const.sub Complex.continuous_normSq |>.div_const _).sqrt
  exact Complex.continuous_normSq.prodMk
    ((Complex.continuous_ofReal.comp hr).mul (Complex.continuous_conj.pow _))

/-- The disk maps into the literal open north neighborhood in invariant coordinates. -/
def northMap (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (w : SliceDisk ξ) : NorthInvariant k ξ :=
  ⟨⟨northFormula k ξ w.val, ⟨positiveSlice k hk ξ w, rfl⟩⟩, w.property⟩

private theorem northMap_continuous (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    Continuous (northMap k hk ξ) :=
  ((northFormula_continuous k ξ).comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

private theorem northMap_surjective (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    Function.Surjective (northMap k hk ξ) := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  rintro ⟨⟨v,z,rfl⟩,hv⟩
  have hz : z.val.1 ≠ 0 := by
    intro e
    have h := z.property
    change -((k : ℝ) * Complex.normSq z.val.1 + Complex.normSq z.val.2) / 2 = ξ at h
    rw [e,map_zero,mul_zero,zero_add] at h
    change Complex.normSq z.val.2 < -2 * ξ at hv
    linarith
  obtain ⟨w,g,he⟩ := positiveSlice_hits k hk ξ z hz
  refine ⟨w,Subtype.ext (Subtype.ext ?_)⟩
  exact ((negativeLevel_orbitRel_iff_invariant k hk ξ hξ (positiveSlice k hk ξ w) z).mp
    (by rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]; exact ⟨g, Subtype.ext he⟩)).symm

/-- The topological fibers of the north-coordinate map are precisely the residual orbits. -/
theorem northMap_eq_iff_root_orbit (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (w v : SliceDisk ξ) :
    northMap k hk ξ w = northMap k hk ξ v ↔
       MulAction.orbitRel (circleRoots k) (SliceDisk ξ) w v := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  have e : northMap k hk ξ w = northMap k hk ξ v ↔
      weightedOrbitInvariant k (positiveSlice k hk ξ w).val =
        weightedOrbitInvariant k (positiveSlice k hk ξ v).val := by
    constructor
    · exact fun h => congrArg (fun t : NorthInvariant k ξ => t.val.val) h
    · exact fun h => Subtype.ext (Subtype.ext h)
  rw [e, ← negativeLevel_orbitRel_iff_invariant k hk ξ hξ,
    MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  have e' : (∃ g : Circle, g • positiveSlice k hk ξ v = positiveSlice k hk ξ w) ↔
      ∃ g : Circle, (action k).smul g (positiveSlice k hk ξ v).val = (positiveSlice k hk ξ w).val := by
    constructor
    · rintro ⟨g,h⟩
      exact ⟨g,congrArg Subtype.val h⟩
    · rintro ⟨g,h⟩
      exact ⟨g,Subtype.ext h⟩
  rw [e',positiveSlice_orbit_iff, MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g,hg,hw⟩
    exact ⟨⟨g,hg⟩,Subtype.ext hw⟩
  · rintro ⟨g,hg⟩
    exact ⟨g.val,g.property,congrArg Subtype.val hg⟩

/-- Compact preimages hold despite the disk being open: first coordinates
keep the preimage away from the omitted boundary. -/
theorem northMap_proper (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    IsProperMap (northMap k hk ξ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨northMap_continuous k hk ξ, ?_⟩
  intro K hK
  let l : NorthInvariant k ξ → ℝ × ℂ := fun t => t.val.val
  have hl : Continuous l := continuous_subtype_val.comp continuous_subtype_val
  have he : Subtype.val '' (northMap k hk ξ ⁻¹' K) = northFormula k ξ ⁻¹' (l '' K) := by
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨northMap k hk ξ t,ht,rfl⟩
    · rintro ⟨t,ht,he⟩
      have hw : Complex.normSq w < -2 * ξ := by
        change (northFormula k ξ w).1 < -2 * ξ
        rw [← he]
        exact t.property
      refine ⟨⟨w,hw⟩, ?_,rfl⟩
      have eq : northMap k hk ξ (⟨w,hw⟩ : SliceDisk ξ) = t :=
        Subtype.ext (Subtype.ext he.symm)
      change northMap k hk ξ (⟨w,hw⟩ : SliceDisk ξ) ∈ K
      rw [eq]
      exact ht
  rw [Subtype.isCompact_iff,he]
  have hc := (hK.image hl).isClosed.preimage (northFormula_continuous k ξ)
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (-2 * ξ))).of_isClosed_subset hc ?_
  rintro w ⟨t,_,he⟩
  have hw : Complex.normSq w < -2 * ξ := by
    change (northFormula k ξ w).1 < -2 * ξ
    rw [← he]
    exact t.property
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le (by simpa only [Complex.normSq_eq_norm_sq] using hw.le)

/-- Actual topology of the north chart, including its central finite isotropy.
The right-hand side is an open subset of V370's actual orbit space in invariant coordinates. -/
def rootDiskHomeomorphNorth (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    MulAction.orbitRel.Quotient (circleRoots k) (SliceDisk ξ) ≃ₜ NorthInvariant k ξ := by
  let f : ContinuousMap (SliceDisk ξ) (NorthInvariant k ξ) :=
    ⟨northMap k hk ξ, northMap_continuous k hk ξ⟩
  have hq : Topology.IsQuotientMap (f : SliceDisk ξ → NorthInvariant k ξ) := (northMap_proper k hk ξ).isClosedMap.isQuotientMap
    (northMap_continuous k hk ξ) (northMap_surjective k hk ξ hξ)
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker f) (fun w v => by
    change MulAction.orbitRel (circleRoots k) (SliceDisk ξ) w v ↔ f w = f v
    exact (northMap_eq_iff_root_orbit k hk ξ hξ w v).symm)).trans (Topology.IsQuotientMap.homeomorph (f := f) hq)

/-- There are precisely k rotations in the root subgroup. -/
theorem circleRoots_card (k : ℕ) (hk : 2 ≤ k) :
    Nat.card (circleRoots k) = k := by
  letI : NeZero k := ⟨by omega⟩
  let f (g : circleRoots k) : rootsOfUnity k ℂ := rootsOfUnity.mkOfPowEq (g.val : ℂ) (by
    rw [← Circle.coe_pow]
    exact congrArg (fun t : Circle => (t : ℂ)) g.property)
  have hf : Function.Bijective f := by
    constructor
    · intro g j h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : rootsOfUnity k ℂ => z.val.val) h))
    · intro z
      let g : Circle := ⟨z.val.val, mem_sphere_zero_iff_norm.2
        (Complex.norm_eq_one_of_mem_rootsOfUnity z.property)⟩
      have hg : g ^ k = 1 := by
        apply Circle.coe_eq_one.mp
        rw [Circle.coe_pow]
        exact (mem_rootsOfUnity' k z.val).mp z.property
      exact ⟨⟨g,hg⟩,Subtype.ext (Units.ext rfl)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]

/-- The lifted rotation action fixes the origin and is free elsewhere. -/
theorem sliceRootAction_fixed_iff (k : ℕ) (ξ : ℝ) (g : circleRoots k) (w : SliceDisk ξ) :
    g • w = w ↔ g = 1 ∨ w.val = 0 := by
  constructor
  · intro e
    by_cases hw : w.val = 0
    · exact Or.inr hw
    have h := congrArg Subtype.val e
    change (g.val : ℂ) * w.val = w.val at h
    have hg : (g.val : ℂ) = 1 := mul_right_cancel₀ hw (h.trans (one_mul _).symm)
    exact Or.inl (Subtype.ext (Circle.coe_eq_one.mp hg))
  · rintro (rfl | hw)
    · exact one_smul _ _
    · apply Subtype.ext
      change (g.val : ℂ) * w.val = w.val
      rw [hw,mul_zero]

/-- The actual north open subset of the full weighted-circle orbit quotient. -/
def weightedNorthOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    Set (MulAction.orbitRel.Quotient Circle (NegativeLevel k ξ)) := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  exact {q | ((negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).val).1 < -2 * ξ}

theorem weightedNorthOpen_isOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    IsOpen (weightedNorthOpen k hk ξ hξ) :=
  isOpen_lt (continuous_fst.comp (continuous_subtype_val.comp
    (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).continuous)) continuous_const

theorem weightedNorthOpen_mk_iff (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (z : NegativeLevel k ξ) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    Quotient.mk (MulAction.orbitRel Circle (NegativeLevel k ξ)) z ∈ weightedNorthOpen k hk ξ hξ
      ↔ z.val.1 ≠ 0 := by
  change Complex.normSq z.val.2 < -2 * ξ ↔ z.val.1 ≠ 0
  have h := z.property
  change -((k : ℝ) * Complex.normSq z.val.1 + Complex.normSq z.val.2) / 2 = ξ at h
  have h' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  constructor
  · intro hl e
    rw [e,map_zero,mul_zero,zero_add] at h
    linarith
  · intro he
    have hp := mul_pos h' (Complex.normSq_pos.mpr he)
    linarith

def rootDiskHomeomorphOrbitOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    MulAction.orbitRel.Quotient (circleRoots k) (SliceDisk ξ) ≃ₜ weightedNorthOpen k hk ξ hξ :=
  (rootDiskHomeomorphNorth k hk ξ hξ).trans
    (((negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).subtype
      (p := weightedNorthOpen k hk ξ hξ)
      (q := fun v => v.val.1 < -2 * ξ) (fun _ => Iff.rfl)).symm)

#print axioms circleRoots_card
#print axioms sliceRootAction_fixed_iff
#print axioms weightedNorthOpen_isOpen
#print axioms weightedNorthOpen_mk_iff
#print axioms rootDiskHomeomorphOrbitOpen
#print axioms northMap_eq_iff_root_orbit
#print axioms northMap_proper
#print axioms rootDiskHomeomorphNorth
end CannasHarness.Smooth.Ch24WeightedCircle
