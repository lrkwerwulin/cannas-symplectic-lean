import CannasHarness.Chapter30ActualBandLiteralFibreDivisionNative

/-! The literal equal-projection pair patch gets the actual old
product coordinates (base,source phase,target phase). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace BookActualNativeFiniteAnchoredPhaseCover

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)

local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)

variable (j : ↥A.centers)
local notation "J" => (A.chart j)
local notation "X" => (O j.val × (G×G))

private def pairFirstPoint (z : S j) : W j.val :=
  ⟨z.val.val.1,((A.literal_fibre_pair_window_membership j z.val).mp z.property).1⟩

private def pairSecondPoint (z : S j) : W j.val :=
  ⟨z.val.val.2,((A.literal_fibre_pair_window_membership j z.val).mp z.property).2⟩

private theorem pairStockBase (u : W j.val) :
    (((J).stockCoordinates u).1).val = p_U u.val :=
  congrArg Subtype.val ((J).stock_coordinates_projects_exact u)

private theorem pairStockWriteBase (q : O j.val) (g : G) :
    p_U ((J).stockCoordinates.symm (q,g)).val = q.val :=
  (pairStockBase A j _).symm.trans
    (congrArg (fun v : O j.val×G => v.1.val) ((J).stockCoordinates.apply_symm_apply (q,g)))

private def pairStockRead (z : S j) : X :=
  let u := (J).stockCoordinates (pairFirstPoint A j z)
  let v := (J).stockCoordinates (pairSecondPoint A j z)
  (u.1,(u.2,v.2))

private def pairStockWrite (p : X) : S j :=
  let u := (J).stockCoordinates.symm (p.1,p.2.1)
  let v := (J).stockCoordinates.symm (p.1,p.2.2)
  ⟨⟨(u.val,v.val),(pairStockWriteBase A j p.1 p.2.1).trans
    (pairStockWriteBase A j p.1 p.2.2).symm⟩,u.property⟩

/-- On the exact open of equal-projection pairs the first
point and second point in the same original stock chart
give (q,g₁,g₂), with one common actual q. The inverse uses
the same physical stock inverse for both representatives. -/
def literalFibrePairStockCoordinates : (S j) ≃ₜ X where
  toFun := pairStockRead A j
  invFun := pairStockWrite A j
  left_inv z := by
    let u := pairFirstPoint A j z
    let v := pairSecondPoint A j z
    have hq : ((J).stockCoordinates u).1 = ((J).stockCoordinates v).1 :=
      Subtype.ext ((pairStockBase A j u).trans (z.val.property.trans (pairStockBase A j v).symm))
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact congrArg Subtype.val ((J).stockCoordinates.symm_apply_apply u)
    · change ((J).stockCoordinates.symm (((J).stockCoordinates u).1,((J).stockCoordinates v).2)).val = v.val
      rw [hq]
      exact congrArg Subtype.val ((J).stockCoordinates.symm_apply_apply v)
  right_inv b := by
    let u := (J).stockCoordinates.symm (b.1,b.2.1)
    let v := (J).stockCoordinates.symm (b.1,b.2.2)
    have hu : (J).stockCoordinates u = (b.1,b.2.1) := (J).stockCoordinates.apply_symm_apply _
    have hv : (J).stockCoordinates v = (b.1,b.2.2) := (J).stockCoordinates.apply_symm_apply _
    apply Prod.ext
    · exact congrArg (fun x : O j.val×G => x.1) hu
    · apply Prod.ext
      · exact congrArg (fun x : O j.val×G => x.2) hu
      · exact congrArg (fun x : O j.val×G => x.2) hv
  continuous_toFun := by
    have hz : Continuous (fun z : S j => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hu : Continuous (pairFirstPoint A j) :=
      IsInducing.subtypeVal.continuous_iff.mpr (continuous_fst.comp hz)
    have hv : Continuous (pairSecondPoint A j) :=
      IsInducing.subtypeVal.continuous_iff.mpr (continuous_snd.comp hz)
    have h₁ := (J).stockCoordinates.continuous.comp hu
    have h₂ := (J).stockCoordinates.continuous.comp hv
    exact (continuous_fst.comp h₁).prodMk ((continuous_snd.comp h₁).prodMk (continuous_snd.comp h₂))
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have h₁ : Continuous (fun p : X => (p.1,p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have h₂ : Continuous (fun p : X => (p.1,p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (continuous_subtype_val.comp ((J).stockCoordinates.symm.continuous.comp h₁)).prodMk
      (continuous_subtype_val.comp ((J).stockCoordinates.symm.continuous.comp h₂))

local notation "Cj" => (A.literalFibrePairStockCoordinates j)

theorem literal_fibre_pair_stock_coordinates_exact (z : S j) :
    ((Cj z).1).val = p_U z.val.val.1 ∧
      (Cj z).2.1 = ((A.stockAt j) z.val.val.1).2 ∧
      (Cj z).2.2 = ((A.stockAt j) z.val.val.2).2 := by
  let u := pairFirstPoint A j z
  let v := pairSecondPoint A j z
  exact ⟨pairStockBase A j u,(congrArg Prod.snd ((J).stock_forward_on u)).symm,
    (congrArg Prod.snd ((J).stock_forward_on v)).symm⟩

theorem literal_fibre_pair_stock_coordinates_inverse_exact (q : O j.val) (g₁ g₂ : G) :
    ((Cj).symm (q,(g₁,g₂))).val.val =
      ((A.stockAt j).toOpenPartialHomeomorph.symm (q.val,g₁),
        (A.stockAt j).toOpenPartialHomeomorph.symm (q.val,g₂)) :=
  Prod.ext ((J).stock_trivialization_inverse q g₁).symm ((J).stock_trivialization_inverse q g₂).symm

/-- Real coordinates, not two independent base values, read
the canonical positive-left division as g₂ g₁⁻¹. -/
theorem literal_fibre_pair_stock_coordinate_division (q : O j.val) (g₁ g₂ : G) :
    A.literalFibreDivision ((Cj).symm (q,(g₁,g₂))).val = g₂*g₁⁻¹ := by
  let z := (Cj).symm (q,(g₁,g₂))
  have h := (Cj).apply_symm_apply (q,(g₁,g₂))
  have h₁ := congrArg (fun p : X => p.2.1) h
  have h₂ := congrArg (fun p : X => p.2.2) h
  obtain ⟨_,hs,ht⟩ := A.literal_fibre_pair_stock_coordinates_exact j z
  exact (A.literal_fibre_division_readout_exact j z.val z.property).trans
    (congrArg₂ (fun y x : G => y*x⁻¹) (ht.symm.trans h₂) (hs.symm.trans h₁))

/-- Membership in another true stock source is controlled
by the one actual quotient point read in this chart. -/
theorem literal_fibre_pair_other_stock_window_iff (i : ↥A.centers) (z : S j) :
    z.val∈S i ↔ (Cj z).1.val∈O i.val := by
  change z.val.val.1∈(A.stockAt i).source ↔ _
  have h := (A.literal_fibre_pair_stock_coordinates_exact j z).1
  rw [h]
  exact (A.stockAt i).mem_source

include A in
theorem literal_fibre_pair_stock_window_cover (z : L) :
    ∃ j : ↥A.centers, z∈S j :=
  A.stock_at_covers_original_band.1 z.val.1

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
