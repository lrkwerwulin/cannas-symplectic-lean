import CannasHarness.Chapter30ActualPairStraightNormalChart
import CannasHarness.Chapter30ActualPairStraightPhysicalChart

/-! The intended actual ambient open is a literal open of U×U.
In the true original stock quotient chart its native coordinate
normal is zero exactly on the same original equal-projection pair.
No Mathlib smooth-embedding or cubical descent assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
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
  {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)
local notation "E_Q" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
variable (j : ↥A.centers)
local notation "Qj" => (A.chart j)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "IN" => (ModelWithCorners.prod IR IQ)
variable (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
local notation "Cq" => (bookActualPairCommonQuotientSource (X:=E_Q) (O j.val) q)
local notation "Tq" => (bookActualPairCommonQuotientTarget (X:=E_Q) (O j.val) q)
local notation "subC" => (book_actual_pair_common_quotient_source_le (X:=E_Q) (O j.val) q)

local notation "Pq" => (A.literalBandPairStraightPhysicalOpen j q)
local notation "Nq" => (bookActualPairNormalOpen (G:=G) Tq)
local notation "κ" => (bookActualPairCommonQuotientDiffeomorph (X:=E_Q) (O j.val) q)
local notation "qS" => (A.literalBandPairStraightBase j q)
local notation "gS" => (A.literalBandPairStraightPhase j q)
local notation "wC" => (A.literalBandPairStraightWriteCoordinates j q)

/-- Same actual ambient product open: both original points project
into the one true restricted quotient chart. -/
def literalBandPairStraightAmbientOpen : Opens (U×U) := bookActualPairAmbientOpen Pq

local notation "Aq" => (A.literalBandPairStraightAmbientOpen j q)

theorem literal_band_pair_straight_ambient_mem (v : U×U) :
    v ∈ Aq ↔ p_U v.1 ∈ Cq ∧ p_U v.2 ∈ Cq := Iff.rfl

variable [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]

/-- The two original native stock legs followed by the actual signed
normal shear, all on their true matching open subtypes. -/
def literalBandPairStraightAmbientDiffeomorph : Diffeomorph IU₂ IN Aq Nq ∞ := by
  let f : Diffeomorph IE IJ Pq (Tq×G) ∞ := A.literalBandPairStraightLegDiffeomorph j q
  let e : Diffeomorph IU₂ IU₂ Aq (Pq×Pq) ∞ := bookActualPairAmbientOpenProductDiffeomorph (E:=E) Pq
  let IZ := ModelWithCorners.prod IJ IJ
  have h₁ : ContMDiff IU₂ IE ∞ (Prod.fst : Pq×Pq → Pq) := contMDiff_fst
  have h₂ : ContMDiff IU₂ IE ∞ (Prod.snd : Pq×Pq → Pq) := contMDiff_snd
  have k₁ : ContMDiff IZ IJ ∞ (Prod.fst : (Tq×G)×(Tq×G) → Tq×G) := contMDiff_fst
  have k₂ : ContMDiff IZ IJ ∞ (Prod.snd : (Tq×G)×(Tq×G) → Tq×G) := contMDiff_snd
  have hmF : ContMDiff IU₂ IZ ∞ (fun p : Pq×Pq => (f p.1,f p.2)) :=
    (f.contMDiff.comp h₁).prodMk (f.contMDiff.comp h₂)
  have hmB : ContMDiff IZ IU₂ ∞ (fun p : (Tq×G)×(Tq×G) => (f.symm p.1,f.symm p.2)) :=
    (f.symm.contMDiff.comp k₁).prodMk (f.symm.contMDiff.comp k₂)
  let m : Diffeomorph IU₂ IZ (Pq×Pq) ((Tq×G)×(Tq×G)) ∞ :=
    ⟨f.toEquiv.prodCongr f.toEquiv,hmF,hmB⟩
  let fwd : Diffeomorph IU₂ (ModelWithCorners.prod IJ IJ) Aq ((Tq×G)×(Tq×G)) ∞ := e.trans m
  let n : Diffeomorph (ModelWithCorners.prod IJ IJ) IN ((Tq×G)×(Tq×G)) Nq ∞ :=
    bookActualPairNormalDiffeomorph (G:=G) (V:=V) Tq
  exact fwd.trans n

local notation "Dq" => (A.literalBandPairStraightAmbientDiffeomorph j q)

/-- Literal straightening coordinates on U×U: both original phases
are preserved and the signed coordinate is second minus first. -/
theorem literal_band_pair_straight_ambient_forward (v : Aq) :
    let u₁ : Pq := ⟨v.val.1,v.property.1⟩
    let u₂ : Pq := ⟨v.val.2,v.property.2⟩
    let x := chartAt E_Q q.val (p_U v.val.1)
    let y := chartAt E_Q q.val (p_U v.val.2)
    (Dq v).val = ((x,(gS u₁,gS u₂)),y-x) := rfl

/-- Literal inverse: reconstruct x and x+n through the very same
quotient chart and use the original stock writes with the old phases. -/
theorem literal_band_pair_straight_ambient_inverse (p : Nq) :
    let x : Tq := ⟨p.val.1.1,p.property.1⟩
    let y : Tq := ⟨p.val.1.1+p.val.2,p.property.2⟩
    ((Dq).symm p).val =
      (A.literalBandStockWrite j (wC (x,p.val.1.2.1)),
        A.literalBandStockWrite j (wC (y,p.val.1.2.2))) := rfl

/-- The zero condition means the literal ORIGINAL two projection
values agree, not equality only in another quotient or an atlas tag. -/
theorem literal_band_pair_straight_normal_zero_iff (w : Aq) :
    (Dq w).val.2 = 0 ↔ p_U w.val.1 = p_U w.val.2 := by
  let u : Pq := ⟨w.val.1,w.property.1⟩
  let v : Pq := ⟨w.val.2,w.property.2⟩
  let x := κ (qS u)
  let y := κ (qS v)
  change y.val-x.val = 0 ↔ (qS u).val = (qS v).val
  rw [sub_eq_zero]
  constructor
  · intro h
    have hyx : y = x := Subtype.ext h
    exact (congrArg (fun p : Cq => p.val) ((κ).injective hyx)).symm
  · intro h
    have hvu : qS v = qS u := Subtype.ext h.symm
    exact congrArg (fun p : Cq => (κ p).val) hvu

/-- The entire zero slice of this chart is exactly the ambient
image of the same literal pair. This produces the actual point
in the previously fixed pair carrier, not a new manifold. -/
theorem literal_band_pair_straight_same_original_zero_slice (w : Aq) :
    (Dq w).val.2 = 0 ↔ ∃ z : L, z.val = w.val := by
  rw [A.literal_band_pair_straight_normal_zero_iff j q]
  constructor
  · intro h; exact ⟨⟨w.val,h⟩,rfl⟩
  · rintro ⟨z,hz⟩
    exact (congrArg (fun p : U×U => p_U p.1) hz).symm.trans
      (z.property.trans (congrArg (fun p : U×U => p_U p.2) hz))

/-- Every true original pair lies in such a common original stock
straightening centered at its actual quotient point. -/
theorem literal_band_pair_straight_chart_at_every_original_pair (z : L) :
    ∃ (i : ↥A.centers) (b : O i.val)
      (w : A.literalBandPairStraightAmbientOpen i b),
      w.val = z.val ∧ (A.literalBandPairStraightAmbientDiffeomorph i b w).val.2 = 0 := by
  obtain ⟨i,hi⟩ := A.literal_fibre_pair_stock_window_cover z
  have hu := ((A.literal_fibre_pair_window_membership i z).mp hi).1
  let b : O i.val := ⟨p_U z.val.1,(A.stockAt i).mem_source.mp hu⟩
  let C := bookActualPairCommonQuotientSource (X:=E_Q) (O i.val) b
  have hb₁ : p_U z.val.1 ∈ C := book_actual_pair_common_quotient_center_mem (X:=E_Q) (O i.val) b
  have hb₂ : p_U z.val.2 ∈ C := z.property ▸ hb₁
  let w : A.literalBandPairStraightAmbientOpen i b := ⟨z.val,hb₁,hb₂⟩
  exact ⟨i,b,w,rfl,(A.literal_band_pair_straight_normal_zero_iff i b w).mpr z.property⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
