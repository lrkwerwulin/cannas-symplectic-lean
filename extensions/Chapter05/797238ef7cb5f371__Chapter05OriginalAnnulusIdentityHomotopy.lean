import CannasHarness.Chapter05ActualOpenAnnulusDynamics
import Mathlib.Topology.Homotopy.Basic

/-! The same general degree-one lift supplies an explicit homotopy to the
identity of the original open-annulus homeomorphism. Straight interpolation
in the strip is deck-equivariant, descends continuously through the quotient,
and stays in the open strip for all times. No isotopy is inferred. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05OriginalAnnulusIdentityHomotopy
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics

private def blend (x y : ℝ) (t : I) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * y

private theorem blend_bounds {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (t : I) : blend x y t ∈ Icc a b := by
  have ht₀ : 0 ≤ (t : ℝ) := t.2.1
  have ht₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine ⟨?_, ?_⟩
  · calc
      a = (1 - (t : ℝ)) * a + (t : ℝ) * a := by ring
      _ ≤ blend x y t := add_le_add (mul_le_mul_of_nonneg_left hx.1 ht₁)
        (mul_le_mul_of_nonneg_left hy.1 ht₀)
  · calc
      blend x y t ≤ (1 - (t : ℝ)) * b + (t : ℝ) * b :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ht₁) (mul_le_mul_of_nonneg_left hy.2 ht₀)
      _ = b := by ring

private theorem blend_open_bounds {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (t : I) : blend x y t ∈ Ioo a b := by
  have h := blend_bounds (x := x) (y := y) (a := min x y) (b := max x y)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ t
  exact ⟨(lt_min hx.1 hy.1).trans_le h.1, h.2.trans_lt (max_lt hx.2 hy.2)⟩

private theorem blend_continuous {X : Type*} [TopologicalSpace X]
    {x y : X → ℝ} {t : X → I} (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun p => blend (x p) (y p) (t p)) := by
  have htc := continuous_subtype_val.comp ht
  exact ((continuous_const.sub htc).mul hx).add (htc.mul hy)

def stripInterpolation {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (z : I × ClosedStrip) : ClosedStrip :=
  (blend z.2.1 (F.toFun z.2).1 z.1,
    ⟨blend (z.2.2 : ℝ) ((F.toFun z.2).2 : ℝ) z.1,
      blend_bounds z.2.2.2 (F.toFun z.2).2.2 z.1⟩)

theorem continuous_stripInterpolation {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) :
    Continuous (stripInterpolation F) := by
  have hF : Continuous (fun z : I × ClosedStrip => F.toFun z.2) :=
    F.continuous_toFun.comp continuous_snd
  exact (blend_continuous (continuous_fst.comp continuous_snd) (continuous_fst.comp hF)
    continuous_fst).prodMk ((blend_continuous
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      (continuous_subtype_val.comp (continuous_snd.comp hF)) continuous_fst).subtype_mk _)

@[simp] theorem stripInterpolation_zero {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (p : ClosedStrip) : stripInterpolation F (0, p) = p := by
  apply Prod.ext
  · simp [stripInterpolation, blend]
  · apply Subtype.ext
    simp [stripInterpolation, blend]

@[simp] theorem stripInterpolation_one {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (p : ClosedStrip) : stripInterpolation F (1, p) = F.toFun p := by
  apply Prod.ext
  · simp [stripInterpolation, blend]
  · apply Subtype.ext
    simp [stripInterpolation, blend]

theorem stripInterpolation_deck {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (t : I) (k : ℤ) (p : ClosedStrip) :
    stripInterpolation F (t, stripDeck k p) = stripDeck k (stripInterpolation F (t, p)) := by
  have h := actual_lift_commutes_deck F k p
  apply Prod.ext
  · change blend (p.1 + (k : ℝ)) (F.toFun (stripDeck k p)).1 t =
      blend p.1 (F.toFun p).1 t + (k : ℝ)
    rw [h]
    simp only [stripDeck_apply, blend]
    ring
  · apply Subtype.ext
    change blend (p.2 : ℝ) ((F.toFun (stripDeck k p)).2 : ℝ) t =
      blend (p.2 : ℝ) ((F.toFun p).2 : ℝ) t
    rw [h]
    rfl

theorem stripInterpolation_stays_interior {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (t : I) {p : ClosedStrip} (hp : p ∈ stripInterior) :
    stripInterpolation F (t, p) ∈ stripInterior :=
  blend_open_bounds hp (actual_lift_preserves_interior F he hp) t

private def chooseStripRep (p : ClosedAnnulus) : ClosedStrip :=
  Classical.choose (annulusCover_surjective p)

private theorem cover_chooseStripRep (p : ClosedAnnulus) :
    annulusCover (chooseStripRep p) = p :=
  Classical.choose_spec (annulusCover_surjective p)

def annulusInterpolation {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (z : I × ClosedAnnulus) : ClosedAnnulus :=
  annulusCover (stripInterpolation F (z.1, chooseStripRep z.2))

theorem annulusInterpolation_projects {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (t : I) (p : ClosedStrip) :
    annulusInterpolation F (t, annulusCover p) = annulusCover (stripInterpolation F (t, p)) := by
  obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck _ p).mp (cover_chooseStripRep (annulusCover p))
  change annulusCover (stripInterpolation F (t, chooseStripRep (annulusCover p))) = _
  rw [hk, stripInterpolation_deck]
  exact (annulusCover_eq_iff_deck _ _).mpr ⟨k, rfl⟩

theorem continuous_annulusInterpolation {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) :
    Continuous (annulusInterpolation F) := by
  let P : I × ClosedStrip → I × ClosedAnnulus := Prod.map id annulusCover
  have hP : IsQuotientMap P := (IsOpenMap.id.prodMap isOpenMap_annulusCover).isQuotientMap
    (continuous_id.prodMap continuous_annulusCover) (fun z => by
      obtain ⟨p, hp⟩ := annulusCover_surjective z.2
      exact ⟨(z.1, p), Prod.ext rfl hp⟩)
  apply hP.continuous_iff.mpr
  exact (continuous_annulusCover.comp (continuous_stripInterpolation F)).congr
    (fun z => (annulusInterpolation_projects F z.1 z.2).symm)

@[simp] theorem annulusInterpolation_zero {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (p : ClosedAnnulus) : annulusInterpolation F (0, p) = p := by
  dsimp [annulusInterpolation]
  rw [stripInterpolation_zero, cover_chooseStripRep]

@[simp] theorem annulusInterpolation_one {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (p : ClosedAnnulus) : annulusInterpolation F (1, p) = e p := by
  dsimp [annulusInterpolation]
  rw [stripInterpolation_one, F.projects, cover_chooseStripRep]

theorem annulusInterpolation_stays_interior {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (t : I)
    {p : ClosedAnnulus} (hp : p ∈ annulusInterior) :
    annulusInterpolation F (t, p) ∈ annulusInterior := by
  have hpc : annulusCover (chooseStripRep p) ∈ annulusInterior := by rwa [cover_chooseStripRep]
  exact stripInterpolation_stays_interior F he t hpc

/-- Continuous-map view of the same restricted homeomorphism. -/
def originalOpenAnnulusCM (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (he : PreservesBoundaryLevels e) : C(annulusInterior, annulusInterior) :=
  ⟨originalOpenAnnulus e he, (originalOpenAnnulus e he).continuous⟩

/-- The original homeomorphism on the literal open annulus is homotopic to the
identity via the same lift. The homotopy is not claimed to be an isotopy. -/
theorem originalOpenAnnulus_homotopic_identity (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    (ContinuousMap.id annulusInterior).Homotopic (originalOpenAnnulusCM e he) := by
  let H : ContinuousMap.Homotopy (ContinuousMap.id annulusInterior)
      (originalOpenAnnulusCM e he) := {
    toFun z := ⟨annulusInterpolation F (z.1, z.2.1),
      annulusInterpolation_stays_interior F he z.1 z.2.2⟩
    continuous_toFun := ((continuous_annulusInterpolation F).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left p := by
      apply Subtype.ext
      exact annulusInterpolation_zero F p.1
    map_one_left p := by
      apply Subtype.ext
      exact annulusInterpolation_one F p.1
  }
  exact ⟨H⟩

#print axioms stripInterpolation_deck
#print axioms annulusInterpolation_projects
#print axioms continuous_annulusInterpolation
#print axioms originalOpenAnnulus_homotopic_identity
end CannasHarness.Ch05OriginalAnnulusIdentityHomotopy
