import CannasHarness.Chapter17ActualKodairaThurstonCoverLiftStrip
import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval

/-! Actual existence and uniqueness of an anchored path lift of the
original quotient projection, by a finite compact interval subdivision
and the previously checked real lift extension on each member. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- Genuine finite time subdivision, subordinate to the pullbacks of
the accepted covering projection's actual evenly covered windows. -/
theorem ktActualCoverPath_subdivision (p : I → ActualKTQuotient) (hp : Continuous p) :
    ∃ (t : ℕ → I) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      ∀ n < N, ∃ W : KTActualCoverWindow, ∀ r ∈ Icc (t n) (t (n+1)), p r ∈ W.region := by
  let c (q : ActualKTQuotient) := p ⁻¹' (ktActualCoverWindowAt q).val.region
  have hc (q : ActualKTQuotient) : IsOpen (c q) := (ktActualCoverWindowAt q).val.open_region.preimage hp
  have hu : univ ⊆ ⋃ q, c q := fun r _ => mem_iUnion.2 ⟨p r,(ktActualCoverWindowAt (p r)).2⟩
  obtain ⟨t,ht₀,ht,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hc hu
  refine ⟨t,N,ht₀,hN N le_rfl,ht,?_⟩
  intro n _
  obtain ⟨q,hq⟩ := hsub n
  exact ⟨(ktActualCoverWindowAt q).val,fun _ hr => hq hr⟩

theorem ktActualPathLift_existsUnique (p : I → ActualKTQuotient) (hp : Continuous p)
    (z₀ : Phase) (h₀ : ktProjection z₀ = p 0) :
    ∃! F : I → Phase, Continuous F ∧ F 0 = z₀ ∧ ∀ r, ktProjection (F r) = p r := by
  obtain ⟨t,N,ht₀,htN,ht,hsub⟩ := ktActualCoverPath_subdivision p hp
  let P (v : I×I) : ActualKTQuotient := p v.2
  have hsub' (n : ℕ) (hn : n < N) : ∃ W : KTActualCoverWindow,
      ∀ a r, r ∈ Icc (t n) (t (n+1)) → P (a,r) ∈ W.region := by
    obtain ⟨W,hW⟩ := hsub n hn
    exact ⟨W,fun _ _ hr => hW _ hr⟩
  obtain ⟨F,hF,hF₀,hFp⟩ := ktLiftThrough_of_subdivision P (hp.comp continuous_snd)
    (fun _ => z₀) continuous_const (fun _ => h₀) t N ht₀ htN ht hsub'
  let G (r : I) := F (0,r)
  have hG : Continuous G := hF.comp (continuous_const.prodMk continuous_id)
  have hG₀ : G 0 = z₀ := hF₀ 0
  have hGp (r : I) : ktProjection (G r) = p r := hFp 0 r unitInterval.le_one'
  refine ⟨G,⟨hG,hG₀,hGp⟩,?_⟩
  rintro E ⟨hE,hE₀,hEp⟩
  exact ktCoverPathLifts_eq p E G hE hG hEp hGp (hE₀.trans hG₀.symm)

def ktActualPathLift (p : I → ActualKTQuotient) (hp : Continuous p) (z₀ : Phase)
    (h₀ : ktProjection z₀ = p 0) : C(I,Phase) :=
  ⟨Classical.choose (ktActualPathLift_existsUnique p hp z₀ h₀).exists,
    (Classical.choose_spec (ktActualPathLift_existsUnique p hp z₀ h₀).exists).1⟩

@[simp] theorem ktActualPathLift_zero (p : I → ActualKTQuotient) (hp : Continuous p) (z₀ : Phase)
    (h₀ : ktProjection z₀ = p 0) : ktActualPathLift p hp z₀ h₀ 0 = z₀ :=
  (Classical.choose_spec (ktActualPathLift_existsUnique p hp z₀ h₀).exists).2.1

theorem ktActualPathLift_projection (p : I → ActualKTQuotient) (hp : Continuous p) (z₀ : Phase)
    (h₀ : ktProjection z₀ = p 0) (r : I) : ktProjection (ktActualPathLift p hp z₀ h₀ r) = p r :=
  (Classical.choose_spec (ktActualPathLift_existsUnique p hp z₀ h₀).exists).2.2 r

/-- The anchored continuous lift gives a literal native path upstairs,
with verified target in the actual fiber of the supplied path's endpoint. -/
theorem ktActualNativePathLift {q₀ q₁ : ActualKTQuotient} (p : Path q₀ q₁) (z₀ : Phase)
    (h : ktProjection z₀ = q₀) :
    ∃ y : Phase, ktProjection y = q₁ ∧ ∃ P : Path z₀ y, ∀ r : I, ktProjection (P r) = p r := by
  have h₀ : ktProjection z₀ = p 0 := h.trans p.source.symm
  let F := ktActualPathLift p p.continuous z₀ h₀
  let y := F 1
  have hF₀ : F 0 = z₀ := ktActualPathLift_zero p p.continuous z₀ h₀
  have hy : ktProjection y = q₁ := (ktActualPathLift_projection p p.continuous z₀ h₀ 1).trans p.target
  let P : Path z₀ y := ⟨F,hF₀,rfl⟩
  exact ⟨y,hy,P,ktActualPathLift_projection p p.continuous z₀ h₀⟩

#print axioms ktActualCoverPath_subdivision
#print axioms ktActualPathLift_existsUnique
#print axioms ktActualPathLift_projection
#print axioms ktActualNativePathLift

end CannasHarness.Ch17ActualKodairaThurston
