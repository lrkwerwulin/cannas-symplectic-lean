import CannasHarness.Chapter05ActualReturningDisks
import CannasHarness.Chapter05CanonicalClosedAnnulusIntersection

/-! The map and lift from the returning disks really induce homeomorphisms on
the open annulus and strip. The original standard-area map is nonwandering
there, proved by the actual finite area and positive mass of open sets. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05ActualOpenAnnulusDynamics
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing
  Ch05NativeStripDisk Ch05ActualReturningDisks Ch05CanonicalClosedAnnulusIntersection

theorem annulusCover_surjective : Surjective annulusCover := by
  intro p
  let x := AddCircle.equivIco (1 : ℝ) 0 p.1
  exact ⟨(x, p.2), Prod.ext AddCircle.coe_equivIco rfl⟩

/-- The unit deck identity extends to every integer, for this same lift. -/
theorem actual_lift_commutes_deck {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (k : ℤ) (p : ClosedStrip) :
    F.toFun (stripDeck k p) = stripDeck k (F.toFun p) := by
  let d : ℝ → ℝ := fun x => (F.toFun (x, p.2)).1 - x
  let r : ℝ → Radius := fun x => (F.toFun (x, p.2)).2
  have hd : Periodic d 1 := by
    intro x
    have h := congrArg Prod.fst (F.deck (x, p.2))
    change (F.toFun (x + 1, p.2)).1 = (F.toFun (x, p.2)).1 + 1 at h
    change (F.toFun (x + 1, p.2)).1 - (x + 1) = (F.toFun (x, p.2)).1 - x
    linarith
  have hr : Periodic r 1 := by
    intro x
    have h := congrArg (fun q : ClosedStrip => q.2) (F.deck (x, p.2))
    exact h
  have hx : d (p.1 + (k : ℝ)) = d p.1 := by simpa only [mul_one] using (hd.int_mul k) p.1
  have hy : r (p.1 + (k : ℝ)) = r p.1 := by simpa only [mul_one] using (hr.int_mul k) p.1
  apply Prod.ext
  · change (F.toFun (p.1 + (k : ℝ), p.2)).1 = (F.toFun p).1 + (k : ℝ)
    dsimp [d] at hx
    linarith
  · exact hy

/-- A lift of the original annulus homeomorphism is genuinely a bijection of the
same closed strip, without assuming an inverse lift or changing its deck shift. -/
theorem actualLift_bijective (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e) :
    Bijective F.toFun := by
  constructor
  · intro p q h
    have hπ : annulusCover p = annulusCover q := e.injective <|
      (F.projects p).symm.trans ((congrArg annulusCover h).trans (F.projects q))
    obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck p q).mp hπ
    have hd : stripDeck k (F.toFun q) = F.toFun q :=
      (actual_lift_commutes_deck F k q).symm.trans ((congrArg F.toFun hk).symm.trans h)
    have hx : (F.toFun q).1 + (k : ℝ) = (F.toFun q).1 := congrArg Prod.fst hd
    have hkR : (k : ℝ) = 0 := by linarith
    have hk0 : k = 0 := by exact_mod_cast hkR
    simpa [hk0] using hk
  · intro q
    obtain ⟨p, hp⟩ := annulusCover_surjective (e.symm (annulusCover q))
    have hπ : annulusCover q = annulusCover (F.toFun p) := by rw [F.projects p, hp, e.apply_symm_apply]
    obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck q (F.toFun p)).mp hπ
    exact ⟨stripDeck k p, (actual_lift_commutes_deck F k p).trans hk.symm⟩

private theorem cover_injective_on_window (c : ℝ) :
    InjOn annulusCover {p : ClosedStrip | p.1 ∈ Ioo (c - 1 / 2) (c + 1 / 2)} := by
  intro p hp q hq heq
  have hp0 : p.1 ∈ Ioo (c - 1 / 2) (c + 1 / 2) := hp
  have hq0 : q.1 ∈ Ioo (c - 1 / 2) (c + 1 / 2) := hq
  have hp' : p.1 ∈ Ico (c - 1 / 2) ((c - 1 / 2) + 1) := ⟨hp0.1.le, by linarith [hp0.2]⟩
  have hq' : q.1 ∈ Ico (c - 1 / 2) ((c - 1 / 2) + 1) := ⟨hq0.1.le, by linarith [hq0.2]⟩
  have h₁ : (p.1 : AddCircle (1 : ℝ)) = (q.1 : AddCircle (1 : ℝ)) :=
    congrArg (fun z : ClosedAnnulus => z.1) heq
  have h₂ : p.2 = q.2 := congrArg (fun z : ClosedAnnulus => z.2) heq
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hp' hq').mp h₁) h₂

/-- Openness follows by projecting a neighborhood to the actual annulus and
pulling it back through a single injective angular window near the image point. -/
theorem actualLift_isOpenMap (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e) :
    IsOpenMap F.toFun := by
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hx, rfl⟩
  let c := (F.toFun x).1
  let W : Set ClosedStrip := {p | p.1 ∈ Ioo (c - 1 / 2) (c + 1 / 2)}
  have hW : IsOpen W := isOpen_Ioo.preimage continuous_fst
  have hxW : F.toFun x ∈ W := by change c ∈ Ioo (c - 1 / 2) (c + 1 / 2); constructor <;> linarith
  let A : Set ClosedStrip := O ∩ F.toFun ⁻¹' W
  have hA : IsOpen A := hO.inter (hW.preimage F.continuous_toFun)
  let V : Set ClosedStrip := W ∩ annulusCover ⁻¹' (e '' (annulusCover '' A))
  have hV : IsOpen V :=
    hW.inter ((e.isOpenMap _ (isOpenMap_annulusCover _ hA)).preimage continuous_annulusCover)
  refine ⟨V, ?_, hV, hxW, annulusCover x, ⟨x, ⟨hx, hxW⟩, rfl⟩, (F.projects x).symm⟩
  intro z hz
  have hzW : z ∈ W := hz.1
  obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := hz.2
  have heq : annulusCover (F.toFun a) = annulusCover z := (F.projects a).trans hza
  exact ⟨a, ha.1, cover_injective_on_window c ha.2 hzW heq⟩

/-- The original given lift, upgraded to a native homeomorphism. -/
def actualLiftHomeomorph (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e) :
    ClosedStrip ≃ₜ ClosedStrip :=
  (Equiv.ofBijective F.toFun (actualLift_bijective e F)).toHomeomorphOfContinuousOpen
    F.continuous_toFun (actualLift_isOpenMap e F)

@[simp] theorem actualLiftHomeomorph_apply (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (p : ClosedStrip) : actualLiftHomeomorph e F p = F.toFun p := rfl

def annulusInterior : Set ClosedAnnulus := {p | (p.2 : ℝ) ∈ Ioo (-1) 1}

theorem isOpen_annulusInterior : IsOpen annulusInterior :=
  isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)

private theorem radius_interior_iff (r : Radius) :
    (r : ℝ) ∈ Ioo (-1) 1 ↔ (r : ℝ) ≠ -1 ∧ (r : ℝ) ≠ 1 :=
  ⟨fun h => ⟨ne_of_gt h.1, ne_of_lt h.2⟩, fun h =>
    ⟨lt_of_le_of_ne r.property.1 h.1.symm, lt_of_le_of_ne r.property.2 h.2⟩⟩

theorem actual_annulus_preserves_interior_iff {e : ClosedAnnulus → ClosedAnnulus}
    (he : PreservesBoundaryLevels e) (p : ClosedAnnulus) :
    p ∈ annulusInterior ↔ e p ∈ annulusInterior := by
  change (p.2 : ℝ) ∈ Ioo (-1) 1 ↔ ((e p).2 : ℝ) ∈ Ioo (-1) 1
  rw [radius_interior_iff, radius_interior_iff]
  exact and_congr (not_congr (he.1 p).symm) (not_congr (he.2 p).symm)

theorem actual_lift_preserves_interior_iff {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (p : ClosedStrip) :
    p ∈ stripInterior ↔ F.toFun p ∈ stripInterior := by
  change (p.2 : ℝ) ∈ Ioo (-1) 1 ↔ (((F.toFun p).2 : Radius) : ℝ) ∈ Ioo (-1) 1
  rw [actual_lift_radial_projects]
  exact actual_annulus_preserves_interior_iff he (annulusCover p)

def originalOpenAnnulus (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (he : PreservesBoundaryLevels e) : annulusInterior ≃ₜ annulusInterior :=
  e.subtype (actual_annulus_preserves_interior_iff he)

def originalOpenStripLift (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) : stripInterior ≃ₜ stripInterior :=
  (actualLiftHomeomorph e F).subtype (actual_lift_preserves_interior_iff F he)

def openAnnulusCover (p : stripInterior) : annulusInterior := ⟨annulusCover p.1, p.2⟩

theorem original_open_strip_projects (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    Semiconj openAnnulusCover (originalOpenStripLift e F he) (originalOpenAnnulus e he) :=
  fun p => Subtype.ext (F.projects p.1)

/-- The true finite-area annulus map is nonwandering on the actual open
annulus. No finite invariant area on the noncompact lift is assumed. -/
theorem original_open_annulus_nonwandering (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (he : PreservesBoundaryLevels e)
    (U : Set annulusInterior) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, ∃ n : ℕ, 0 < n ∧ (originalOpenAnnulus e he : annulusInterior → annulusInterior)^[n] p ∈ U := by
  letI := closedAnnulusArea_finite
  letI := closedAnnulusArea_openPos
  let A := (Subtype.val : annulusInterior → ClosedAnnulus) '' U
  have hA : IsOpen A := isOpen_annulusInterior.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hAne : A.Nonempty := hne.image _
  obtain ⟨_, ⟨p, hp, rfl⟩, n, hn, hret⟩ :=
    hμ.exists_mem_iterate_mem hA.measurableSet.nullMeasurableSet (ne_of_gt (hA.measure_pos _ hAne))
  have hsemi : Semiconj (Subtype.val : annulusInterior → ClosedAnnulus)
      (originalOpenAnnulus e he) e := fun _ => rfl
  obtain ⟨q, hq, hqr⟩ := hret
  have hpq : (originalOpenAnnulus e he : annulusInterior → annulusInterior)^[n] p = q :=
    Subtype.ext ((hsemi.iterate_right n p).trans hqr.symm)
  exact ⟨p, hp, n, Nat.pos_of_ne_zero hn, hpq ▸ hq⟩

#print axioms actual_lift_commutes_deck
#print axioms actualLift_bijective
#print axioms actualLift_isOpenMap
#print axioms original_open_strip_projects
#print axioms original_open_annulus_nonwandering
end CannasHarness.Ch05ActualOpenAnnulusDynamics
