import CannasHarness.Chapter28CompactPhaseNeighborhoodExclusion
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28CompactPhaseNeighborhoodExclusion

variable {G E N : Type*} [AddCommGroup G] [TopologicalSpace G]
  [PseudoMetricSpace E] [Zero E] [TopologicalSpace N] [AddAction G N]

/-- The literal full phase map on the smaller disk, with no auxiliary
quotient or replacement of the acted-on carrier. -/
def compactClockLocalPhaseProduct (σ : E → N) (δ : ℝ)
    (x : G × Metric.ball (0:E) δ) : N :=
  x.1 +ᵥ σ x.2.1

/-- Its actual open image as a product of phases with a true disk. -/
structure CompactClockSaturatedProduct (r : N) (σ : E → N) (ε : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < ε
  isOpenEmbedding_product : IsOpenEmbedding (compactClockLocalPhaseProduct (G:=G) σ radius)
  center_mem : r ∈ range (compactClockLocalPhaseProduct (G:=G) σ radius)
  saturated : ∀ (a : G) (x : N),
    a +ᵥ x ∈ range (compactClockLocalPhaseProduct (G:=G) σ radius) ↔
      x ∈ range (compactClockLocalPhaseProduct (G:=G) σ radius)

/-- The inverse uses the actual subspace topology on the open
saturation, and the forward map is the original phase action. -/
def CompactClockSaturatedProduct.homeomorph {r : N} {σ : E → N} {ε : ℝ}
    (B : CompactClockSaturatedProduct (G:=G) r σ ε) :
    G × Metric.ball (0:E) B.radius ≃ₜ range (compactClockLocalPhaseProduct (G:=G) σ B.radius) :=
  B.isOpenEmbedding_product.isEmbedding.toHomeomorph

theorem CompactClockSaturatedProduct.homeomorph_apply {r : N} {σ : E → N} {ε : ℝ}
    (B : CompactClockSaturatedProduct (G:=G) r σ ε) (x : G × Metric.ball (0:E) B.radius) :
    (B.homeomorph x : N) = x.1 +ᵥ σ x.2.1 := rfl

theorem CompactClockSaturatedProduct.open_image {r : N} {σ : E → N} {ε : ℝ}
    (B : CompactClockSaturatedProduct (G:=G) r σ ε) :
    IsOpen (range (compactClockLocalPhaseProduct (G:=G) σ B.radius)) :=
  B.isOpenEmbedding_product.isOpen_range

/-- Fixed phase translation as the actual topological self-equivalence
of the level, using continuity of the same original joint action. -/
private def phaseTranslation (hAct : Continuous (fun x : G × N ↦ x.1 +ᵥ x.2))
    (a : G) : N ≃ₜ N where
  toFun x := a +ᵥ x
  invFun x := (-a) +ᵥ x
  left_inv x := by
    change (-a) +ᵥ (a +ᵥ x) = x
    rw [←add_vadd,neg_add_cancel,zero_vadd]
  right_inv x := by
    change a +ᵥ ((-a) +ᵥ x) = x
    rw [←add_vadd,add_neg_cancel,zero_vadd]
  continuous_toFun := hAct.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := hAct.comp (continuous_const.prodMk continuous_id)

variable [CompactSpace G] [ContinuousAdd G] [T2Space N]

/-- Shrink the given true short product box only in its transverse
direction. Compact phase exclusion rules out identifications by all
outer phases; the short box handles the remaining actual phases.
The actual full-circle product is open by translating that short
box, so its inverse on the open saturation is continuous. -/
theorem exists_compactClockSaturatedProduct
    (hAct : Continuous (fun x : G × N ↦ x.1 +ᵥ x.2))
    (π : ℝ → G) (hπ : Continuous π) (hπ0 : π 0 = 0)
    (r : N) (hFree : ∀ a : G, a +ᵥ r = r → a = 0)
    (ε : ℝ) (hε : 0 < ε) (hPhase : IsOpen (π '' Metric.ball (0:ℝ) ε))
    (σ : E → N) (hσ0 : σ 0 = r)
    (ψ : OpenPartialHomeomorph (ℝ × E) N)
    (hBox : ψ.source = Metric.ball (0:ℝ) ε ×ˢ Metric.ball (0:E) ε)
    (hRead : ∀ x ∈ ψ.source, ψ x = π x.1 +ᵥ σ x.2) :
    Nonempty (CompactClockSaturatedProduct (G:=G) r σ ε) := by
  let I := Metric.ball (0:ℝ) ε
  let D₀ := Metric.ball (0:E) ε
  let U := π '' I
  have hI0 : (0:ℝ) ∈ I := Metric.mem_ball_self hε
  have hD₀0 : (0:E) ∈ D₀ := Metric.mem_ball_self hε
  have hU0 : (0:G) ∈ U := ⟨0,hI0,hπ0⟩
  have hNo (a : G) (ha : a ∉ U) : a +ᵥ r ≠ r :=
    fun he => ha ((hFree a he).symm ▸ hU0)
  obtain ⟨W,hW,hrW,hExcl⟩ := exists_open_excluding_outer_phase_coincidences
    (fun x : G × N => x.1 +ᵥ x.2) hAct r U hPhase hNo
  have hAxis (w : E) (hw : w ∈ D₀) : ψ (0,w) = σ w := by
    have hx : ((0:ℝ),w) ∈ ψ.source := hBox.symm ▸ ⟨hI0,hw⟩
    exact (hRead (0,w) hx).trans (by rw [hπ0,zero_vadd])
  have hσ : ContinuousOn σ D₀ := by
    have hσ' : ContinuousOn (fun w : E => ψ (0,w)) D₀ :=
      ψ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => hBox.symm ▸ ⟨hI0,hx⟩)
    exact hσ'.congr (fun w hw => (hAxis w hw).symm)
  have hNeed : σ ⁻¹' W ∩ D₀ ∈ 𝓝 (0:E) := by
    have hn : D₀ ∈ 𝓝 (0:E) := Metric.isOpen_ball.mem_nhds hD₀0
    have ha : ContinuousAt σ (0:E) := hσ.continuousAt hn
    exact inter_mem (ha.preimage_mem_nhds (hW.mem_nhds (hσ0.symm ▸ hrW))) hn
  obtain ⟨d,hd,hdN⟩ := Metric.mem_nhds_iff.mp hNeed
  let δ := min d ε / 2
  let D := Metric.ball (0:E) δ
  have hδ : 0 < δ := half_pos (lt_min hd hε)
  have hδd : δ < d := (half_lt_self (lt_min hd hε)).trans_le (min_le_left _ _)
  have hδε : δ < ε := (half_lt_self (lt_min hd hε)).trans_le (min_le_right _ _)
  have hD : D ⊆ σ ⁻¹' W ∩ D₀ := (Metric.ball_subset_ball hδd.le).trans hdN
  have hD₀ : D ⊆ D₀ := fun _ hx => (hD hx).2
  have hDW (x : D) : σ x.1 ∈ W := (hD x.2).1
  let F := compactClockLocalPhaseProduct (G:=G) σ δ
  have hσD : Continuous (fun x : D => σ x.1) :=
    hσ.comp_continuous continuous_subtype_val (fun x => hD₀ x.2)
  have hF : Continuous F := hAct.comp (continuous_fst.prodMk (hσD.comp continuous_snd))
  have hFI : Injective F := by
    intro x y hxy
    change x.1 +ᵥ σ x.2.1 = y.1 +ᵥ σ y.2.1 at hxy
    let a := x.1-y.1
    have he : a +ᵥ σ x.2.1 = σ y.2.1 := by
      calc
        a +ᵥ σ x.2.1 = (-y.1) +ᵥ (x.1 +ᵥ σ x.2.1) := by
          change (x.1-y.1) +ᵥ _ = _
          rw [sub_eq_add_neg,add_comm x.1 (-y.1),add_vadd]
        _ = (-y.1) +ᵥ (y.1 +ᵥ σ y.2.1) := congrArg (fun v : N => (-y.1) +ᵥ v) hxy
        _ = σ y.2.1 := by rw [←add_vadd,neg_add_cancel,zero_vadd]
    have ha : a ∈ U := by
      by_contra hn
      exact hExcl a hn (σ x.2.1) (hDW x.2) (σ y.2.1) (hDW y.2) he
    obtain ⟨t,ht,hta⟩ := ha
    have hx : (t,x.2.1) ∈ ψ.source := hBox.symm ▸ ⟨ht,hD₀ x.2.2⟩
    have hy : ((0:ℝ),y.2.1) ∈ ψ.source := hBox.symm ▸ ⟨hI0,hD₀ y.2.2⟩
    have he' : ψ (t,x.2.1) = ψ (0,y.2.1) :=
      (hRead _ hx).trans ((congrArg (fun g : G => g +ᵥ σ x.2.1) hta).trans
        (he.trans (hAxis y.2.1 (hD₀ y.2.2)).symm))
    have hP := ψ.injOn hx hy he'
    have ht0 : t = 0 := congrArg Prod.fst hP
    have hz : x.1-y.1 = 0 := hta.symm.trans ((congrArg π ht0).trans hπ0)
    exact Prod.ext (sub_eq_zero.mp hz) (Subtype.ext (congrArg Prod.snd hP))
  have hFO : IsOpenMap F := by
    intro Q hQ
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x,hx,rfl⟩
    let i : ℝ × D → ℝ × E := Prod.map id Subtype.val
    let R : ℝ × D → G × D := fun b => (x.1 + π b.1,b.2)
    let B := R ⁻¹' Q ∩ (Prod.fst : ℝ × D → ℝ) ⁻¹' I
    let e := phaseTranslation hAct x.1
    have hR : Continuous R :=
      (continuous_const.add (hπ.comp continuous_fst)).prodMk continuous_snd
    have hB : IsOpen B := (hQ.preimage hR).inter (Metric.isOpen_ball.preimage continuous_fst)
    have hB0 : ((0:ℝ),x.2) ∈ B := by
      refine ⟨?_,hI0⟩
      change (x.1+π 0,x.2) ∈ Q
      rwa [hπ0,add_zero]
    have hInc : IsOpenMap (Subtype.val : D → E) :=
      (show IsOpen D from Metric.isOpen_ball).isOpenMap_subtype_val
    have hi : IsOpenMap i := (Homeomorph.refl ℝ).isOpenMap.prodMap hInc
    have hiS : i '' B ⊆ ψ.source := by
      rintro _ ⟨b,hb,rfl⟩
      exact hBox.symm ▸ ⟨hb.2,hD₀ b.2.2⟩
    let O := e '' (ψ '' (i '' B))
    have hO : IsOpen O := e.isOpenMap _ (ψ.isOpen_image_of_subset_source (hi _ hB) hiS)
    have hxO : F x ∈ O := by
      refine ⟨ψ (0,x.2.1),⟨i (0,x.2),⟨(0,x.2),hB0,rfl⟩,rfl⟩,?_⟩
      exact congrArg (fun y : N => x.1 +ᵥ y) (hAxis x.2.1 (hD₀ x.2.2))
    have hSub : O ⊆ F '' Q := by
      rintro _ ⟨_,⟨_,⟨b,hb,rfl⟩,rfl⟩,rfl⟩
      refine ⟨R b,hb.1,?_⟩
      have hbi : i b ∈ ψ.source := hiS ⟨b,hb,rfl⟩
      have hh := hRead (i b) hbi
      change ψ (i b) = π b.1 +ᵥ σ b.2.1 at hh
      change (x.1+π b.1) +ᵥ σ b.2.1 = x.1 +ᵥ ψ (i b)
      rw [hh,add_vadd]
    exact mem_of_superset (hO.mem_nhds hxO) hSub
  have hEmb : IsOpenEmbedding F := .of_continuous_injective_isOpenMap hF hFI hFO
  have hr : r ∈ range F :=
    ⟨(0,⟨0,Metric.mem_ball_self hδ⟩), (zero_vadd G (σ 0)).trans hσ0⟩
  have hSatF (a : G) (x : N) (hx : x ∈ range F) : a +ᵥ x ∈ range F := by
    obtain ⟨b,rfl⟩ := hx
    refine ⟨(a+b.1,b.2),?_⟩
    exact add_vadd a b.1 (σ b.2.1)
  have hSat (a : G) (x : N) : a +ᵥ x ∈ range F ↔ x ∈ range F := by
    refine ⟨fun hx => ?_, hSatF a x⟩
    have h := hSatF (-a) (a +ᵥ x) hx
    rwa [←add_vadd,neg_add_cancel,zero_vadd] at h
  exact ⟨⟨δ,hδ,hδε,hEmb,hr,hSat⟩⟩

#print axioms CompactClockSaturatedProduct.homeomorph_apply
#print axioms CompactClockSaturatedProduct.open_image
#print axioms exists_compactClockSaturatedProduct
end CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
