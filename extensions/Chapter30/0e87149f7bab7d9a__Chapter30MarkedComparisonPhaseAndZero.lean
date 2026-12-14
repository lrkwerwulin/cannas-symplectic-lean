import CannasHarness.Chapter30MarkedRestrictedEndpointComparison

/-! The actual restricted compositions preserve the original
group phases in both directions. The marked affine comparison
detects the literal zero normal coordinate, because its true
linear map fixes the horizontal subspace and is injective. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

section Phase
variable {G X Y : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (R : G →* X ≃L[ℝ] X) (R' : G →* Y ≃L[ℝ] Y)

theorem marked_affine_endpoint_phase
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (hT : Φ.target ⊆ e.source)
    (hU : ∀ g : G, MapsTo (R g) Φ.source Φ.source)
    (hΦ : ∀ g : G, ∀ p ∈ Φ.source, Φ (R g p) = R g (Φ p))
    (he : ∀ g : G, ∀ q ∈ e.source, e (R g q) = R' g (e q)) :
    let d := markedAffineEndpointComposition e Φ
    ∀ g : G, MapsTo (R g) d.source d.source ∧ MapsTo (R' g) d.target d.target ∧
      (∀ p ∈ d.source, d (R g p) = R' g (d p)) ∧
      (∀ q ∈ d.target, d.symm (R' g q) = R g (d.symm q)) := by
  let d := markedAffineEndpointComposition e Φ
  change ∀ g : G, MapsTo (R g) d.source d.source ∧ MapsTo (R' g) d.target d.target ∧
    (∀ p ∈ d.source, d (R g p) = R' g (d p)) ∧
    (∀ q ∈ d.target, d.symm (R' g q) = R g (d.symm q))
  have hSrc : d.source = Φ.source := (marked_affine_endpoint_domains e Φ hT).1
  intro g
  have hS : MapsTo (R g) d.source d.source := by rw [hSrc]; exact hU g
  have hF (p : X) (hp : p ∈ d.source) : d (R g p) = R' g (d p) := by
    have hp' : p ∈ Φ.source := hSrc ▸ hp
    change e (Φ (R g p)) = R' g (e (Φ p))
    rw [hΦ g p hp',he g (Φ p) (hT (Φ.map_source hp'))]
  have hY (q : Y) (hq : q ∈ d.target) :
      R' g q ∈ d.target ∧ d.symm (R' g q) = R g (d.symm q) := by
    let p := d.symm q
    have hp : p ∈ d.source := d.map_target hq
    have hgp : R g p ∈ d.source := hS hp
    have hEq : d (R g p) = R' g q :=
      (hF p hp).trans (congrArg (fun q => R' g q) (d.right_inv hq))
    refine ⟨hEq ▸ d.map_source hgp,?_⟩
    calc
      _ = d.symm (d (R g p)) := congrArg d.symm hEq.symm
      _ = _ := d.left_inv hgp
  exact ⟨hS,fun q hq => (hY q hq).1,hF,fun q hq => (hY q hq).2⟩

end Phase

section Marks
variable {E N N' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)

theorem marked_affine_jet_normal_zero_iff
    (A : E → X ≃L[ℝ] Y) (p : X)
    (hFix : ∀ t : E, A p.1 (t,0) = (t,0)) :
    (markedAffineJet A p).2 = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    have hB : (A p.1 (0,p.2)).2 = 0 := by
      simpa only [markedAffineJet,Prod.snd_add,zero_add] using h
    let a := (A p.1 (0,p.2)).1
    have hA : A p.1 (0,p.2) = A p.1 (a,0) := by
      rw [hFix]
      exact Prod.ext rfl hB
    exact congrArg Prod.snd ((A p.1).injective hA)
  · rintro h
    simp only [markedAffineJet,Prod.snd_add,zero_add,h]
    change (A p.1 (0:X)).2 = 0
    rw [map_zero]
    rfl

variable [CompleteSpace E] [CompleteSpace N]

theorem MarkedSpatialSmallWindow.initial_in_literal_radial_core
    {O : Set X} {B δ : X → Two} {α : X → Cov} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ Metric.closedBall c (r/2)) :
    p ∈ markedRadialCore O := by
  obtain ⟨hStart,hPath,_⟩ := W.picard.limit_solves_unit hp
  have hh := W.picard.path_in_domain hPath (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  change (markedPicardLimit (markedRelativeMoserVector B δ α) p 0,(0:ℝ)) ∈
    markedPencilLocus B δ (markedRadialCore O) at hh
  rw [hStart] at hh
  exact hh.1.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CompleteSpace N] in
theorem marked_radial_core_contains_marked_base
    {O : Set X} {p : X} (hp : p ∈ markedRadialCore O) :
    (p.1,(0:N)) ∈ O := by
  have h := hp 0 (by norm_num)
  change (p.1,(0:ℝ) • p.2) ∈ O at h
  simpa only [zero_smul] using h

end Marks
end Cannas.ActualCoisotropicAffine
