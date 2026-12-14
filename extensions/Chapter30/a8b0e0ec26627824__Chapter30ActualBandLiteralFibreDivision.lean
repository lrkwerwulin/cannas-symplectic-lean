import CannasHarness.Chapter30ActualBandLiteralStockOverlapTranslations

/-! Joint division is defined only for actual pairs in the same
original physical projection fiber. The phase is positive-left:
δ(u,v) • u = v. Its local expression uses joint phase readouts,
not a separately chosen section on the whole quotient. -/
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

section PhysicalPair

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (hμ : Continuous μ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- The literal fiber product of the original physical
band with itself over its original orbit class map, with
the inherited topology of an actual subtype of U × U. -/
abbrev BookActualBandLiteralFibrePair :=
  { w : U×U // p_U w.1 = p_U w.2 }

local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Source first: (g,u) represents the pair (u,g • u) in
the genuine original fiber product. -/
def bookActualBandFibrePairFromAction (w : G×U) : L :=
  ⟨(w.2,aU w.1 w.2),(book_actual_band_original_smul_class hμ w.1 w.2).symm⟩

end PhysicalPair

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
local notation "D" => (BookActualBandLiteralFibre (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "T" => (BookActualBandFibreTagTotal (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "τT" => (bookActualBandFibreTagTopology (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "aD" => (bookActualBandLiteralFibreAction (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "fA" => (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=c) (r:=r) hμ)

include A in
theorem literal_fibre_pair_exists_unique (z : L) :
    ∃! g : G, aU g z.val.1 = z.val.2 := by
  let q := p_U z.val.1
  letI := aD q
  let u : D q := ⟨z.val.1,rfl⟩
  let v : D q := ⟨z.val.2,z.property.symm⟩
  obtain ⟨g,hg,hu⟩ := A.literal_stock_fibre_unique_translate q u v
  exact ⟨g,congrArg (fun d : D q => d.val) hg,fun _ hk => hu _ (Subtype.ext hk)⟩

/-- Canonical group element (target divided by source for
a left action). The witness is unique on the literal pair. -/
def literalFibreDivision (z : L) : G :=
  Classical.choose (A.literal_fibre_pair_exists_unique z)

theorem literal_fibre_division_acts (z : L) :
    aU (A.literalFibreDivision z) z.val.1 = z.val.2 :=
  (Classical.choose_spec (A.literal_fibre_pair_exists_unique z)).1

theorem literal_fibre_division_eq_iff (z : L) (g : G) :
    A.literalFibreDivision z = g ↔ aU g z.val.1 = z.val.2 := by
  constructor
  · intro h
    exact h ▸ A.literal_fibre_division_acts z
  · intro h
    exact ((Classical.choose_spec (A.literal_fibre_pair_exists_unique z)).2 g h).symm

/-- The label of composable physical pairs multiplies in
target-after-source order, without a commutativity step. -/
theorem literal_fibre_division_comp (u v w : U) (huv : p_U u = p_U v) (hvw : p_U v = p_U w) :
    A.literalFibreDivision ⟨(u,w),huv.trans hvw⟩ =
      A.literalFibreDivision ⟨(v,w),hvw⟩ * A.literalFibreDivision ⟨(u,v),huv⟩ := by
  let g := A.literalFibreDivision ⟨(v,w),hvw⟩
  let k := A.literalFibreDivision ⟨(u,v),huv⟩
  apply (A.literal_fibre_division_eq_iff _ (g*k)).2
  have hk : aU k u = v := A.literal_fibre_division_acts ⟨(u,v),huv⟩
  have hg : aU g v = w := A.literal_fibre_division_acts ⟨(v,w),hvw⟩
  exact (mul_smul (β:=U₀) g k u).trans ((congrArg (aU g) hk).trans hg)

/-- In each genuine selected stock chart the original joint
division is the target phase times inverse source phase. -/
theorem literal_fibre_division_stock_formula (j : ↥A.centers) (z : L)
    (hq : p_U z.val.1∈(A.stockAt j).baseSet) :
    A.literalFibreDivision z = ((A.stockAt j) z.val.2).2 * (((A.stockAt j) z.val.1).2)⁻¹ := by
  let q := p_U z.val.1
  letI := aD q
  let u : D q := ⟨z.val.1,rfl⟩
  let v : D q := ⟨z.val.2,z.property.symm⟩
  let f := A.literalFibreChart j q hq
  let g := A.literalFibreDivision z
  have huv : g • u = v := Subtype.ext (A.literal_fibre_division_acts z)
  have hphase : f v = g * f u :=
    (congrArg (fun w : D q => f w) huv.symm).trans (A.literal_stock_fibre_chart_left j q hq g u)
  calc
    g = (g * f u) * (f u)⁻¹ := by rw [mul_assoc,mul_inv_cancel,mul_one]
    _ = f v * (f u)⁻¹ := congrArg (· * (f u)⁻¹) hphase.symm
    _ = ((A.stockAt j) z.val.2).2 * (((A.stockAt j) z.val.1).2)⁻¹ :=
      congrArg₂ (fun x y : G => x*y⁻¹) (A.literal_fibre_chart_exact j q hq v 1).1
        (A.literal_fibre_chart_exact j q hq u 1).1

/-- At a true common orbit class both physical phase values
are transported by the SAME original right overlap gauge.
It cancels in target-times-inverse-source, in the displayed
order, so this uses even the original nonabelian law. -/
theorem literal_fibre_division_overlap_cancellation (i j : ↥A.centers) (z : L)
    (q : A.literalStockJointOverlap i j) (hq : q.val = p_U z.val.1) :
    let ei := A.stockAt i
    let ej := A.stockAt j
    let d := A.literalStockOverlapGauge i j q
    (ej z.val.1).2 = (ei z.val.1).2*d ∧
    (ej z.val.2).2 = (ei z.val.2).2*d ∧
    (ej z.val.2).2 * ((ej z.val.1).2)⁻¹ =
      (ei z.val.2).2 * ((ei z.val.1).2)⁻¹ := by
  letI := τT
  intro ei ej d
  let ti := A.taggedStockAt i
  let tj := A.taggedStockAt j
  have phase (u : U) (hu : p_U u = q.val) : (ej u).2 = (ei u).2*d := by
    let w : T := Bundle.TotalSpace.mk q.val (⟨u,hu⟩ : D q.val)
    have hi : w.proj∈ti.baseSet := q.property.1
    have hcoord := ti.coordChange_apply_snd tj hi
    have hmul := A.tagged_stock_overlap_coord_change i j q (ti w).2
    have he : (tj w).2 = (ti w).2*d := hcoord.symm.trans hmul
    exact he
  have hu := phase z.val.1 hq.symm
  have hv := phase z.val.2 (z.property.symm.trans hq.symm)
  refine ⟨hu,hv,?_⟩
  rw [hu,hv,mul_inv_rev,mul_assoc,← mul_assoc d, mul_inv_cancel,one_mul]

/-- The original action relation is precisely G × U, with
inverse obtained by the uniquely determined physical division
and the original source representative. -/
def literalFibrePairEquiv : (G×U) ≃ L where
  toFun := fA
  invFun z := (A.literalFibreDivision z,z.val.1)
  left_inv w := by
    refine Prod.ext ?_ ?_
    · exact (A.literal_fibre_division_eq_iff (fA w) w.1).2 rfl
    · rfl
  right_inv z := Subtype.ext (Prod.ext rfl (A.literal_fibre_division_acts z))

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
