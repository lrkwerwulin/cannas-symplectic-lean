import CannasHarness.Chapter30ActualPairStraightQuotientChart

/-! Exact smooth product charts on open carriers and the signed
normal coordinate. The ingredients are applied to the true physical
and quotient opens in the next file. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section PhysicalAmbientProduct
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace U] [ChartedSpace E U]
variable (P : Opens U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => (ModelWithCorners.prod IE IE)

/-- A literal product open of the original ambient U×U. -/
def bookActualPairAmbientOpen : Opens (U×U) :=
  ⟨(P : Set U) ×ˢ (P : Set U),P.isOpen.prod P.isOpen⟩

/-- The inherited ambient-open atlas and the product of the two
inherited leg-open atlases have smooth identity-value maps both ways. -/
def bookActualPairAmbientOpenProductDiffeomorph :
    Diffeomorph IP IP (bookActualPairAmbientOpen P) (P×P) ∞ := by
  let A := bookActualPairAmbientOpen P
  let f (w : A) : P×P := (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
  let g (w : P×P) : A := ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
  have hv : ContMDiff IP IP ∞ (Subtype.val : A → U×U) := contMDiff_subtype_val
  have h₁ : ContMDiff IP IE ∞ (fun w : A => (f w).1) :=
    (ContMDiff.subtypeVal_comp_iff P (fun w : A => (f w).1)).mp (contMDiff_fst.comp hv)
  have h₂ : ContMDiff IP IE ∞ (fun w : A => (f w).2) :=
    (ContMDiff.subtypeVal_comp_iff P (fun w : A => (f w).2)).mp (contMDiff_snd.comp hv)
  have hP : ContMDiff IE IE ∞ (Subtype.val : P → U) := contMDiff_subtype_val
  have hg : ContMDiff IP IP ∞ g := (ContMDiff.subtypeVal_comp_iff A g).mp
    ((hP.comp contMDiff_fst).prodMk (hP.comp contMDiff_snd))
  exact ⟨⟨f,g,fun w => Subtype.ext (Prod.eta w.val),fun w => Prod.ext rfl rfl⟩,h₁.prodMk h₂,hg⟩

theorem book_actual_pair_ambient_product_forward (w : bookActualPairAmbientOpen P) :
    ((bookActualPairAmbientOpenProductDiffeomorph (E:=E) P w).1.val,
      (bookActualPairAmbientOpenProductDiffeomorph (E:=E) P w).2.val) = w.val :=
  Prod.eta w.val

theorem book_actual_pair_ambient_product_reverse (w : P×P) :
    ((bookActualPairAmbientOpenProductDiffeomorph (E:=E) P).symm w).val =
      (w.1.val,w.2.val) := rfl

end PhysicalAmbientProduct

section SignedNormalDifference
variable {X G V : Type*} [NormedAddCommGroup X] [TopologicalSpace G]
variable (T : Opens X)
local notation "IX" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "IJ" => (ModelWithCorners.prod IX IV)
local notation "IZ" => (ModelWithCorners.prod IJ IJ)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IR" => (ModelWithCorners.prod IX IG)
local notation "IN" => (ModelWithCorners.prod IR IX)
local notation "Z" => ((T×G) × (T×G))
local notation "N₀" => ((X×(G×G))×X)

/-- No full-box simplification: the first original quotient coordinate
is in T and the sum x+n (the second original coordinate) is in T. -/
def bookActualPairNormalOpen : Opens N₀ := by
  let f (u : N₀) : X := u.1.1
  let g (u : N₀) : X := u.1.1+u.2
  have hf : Continuous f := continuous_fst.comp continuous_fst
  have hg : Continuous g := hf.add continuous_snd
  exact ⟨f ⁻¹' T ∩ g ⁻¹' T,(T.isOpen.preimage hf).inter (T.isOpen.preimage hg)⟩

local notation "N" => (bookActualPairNormalOpen (G:=G) T)

theorem book_actual_pair_normal_open_mem (p : N₀) : p∈N ↔ p.1.1∈T ∧ p.1.1+p.2∈T := Iff.rfl

/-- The signed difference is second minus first. Both original
phase coordinates are retained literally. -/
def bookActualPairNormalRead (w : Z) : N :=
  ⟨((w.1.1.val,(w.1.2,w.2.2)),w.2.1.val-w.1.1.val),w.1.1.property,by
    change w.1.1.val + (w.2.1.val-w.1.1.val) ∈ T
    rw [add_comm,sub_add_cancel]
    exact w.2.1.property⟩

def bookActualPairNormalWrite (u : N) : Z :=
  ((⟨u.val.1.1,u.property.1⟩,u.val.1.2.1),
    (⟨u.val.1.1+u.val.2,u.property.2⟩,u.val.1.2.2))

local notation "nf" => (bookActualPairNormalRead (G:=G) T)
local notation "ng" => (bookActualPairNormalWrite (G:=G) T)

theorem book_actual_pair_normal_left_inverse : LeftInverse ng nf := by
  intro w
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change w.1.1.val + (w.2.1.val-w.1.1.val) = w.2.1.val
  rw [add_comm,sub_add_cancel]

theorem book_actual_pair_normal_right_inverse : RightInverse ng nf := by
  intro u
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change u.val.1.1 + u.val.2 - u.val.1.1 = u.val.2
  exact add_sub_cancel_left _ _

variable [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V G]

theorem book_actual_pair_normal_read_smooth : ContMDiff IZ IN ∞ nf := by
  let p (w : Z) : T×G := w.1
  let q (w : Z) : T×G := w.2
  have hp : ContMDiff IZ IJ ∞ p := contMDiff_fst
  have hq : ContMDiff IZ IJ ∞ q := contMDiff_snd
  have hi : ContMDiff IX IX ∞ (Subtype.val : T → X) := contMDiff_subtype_val
  have hx : ContMDiff IZ IX ∞ (fun w : Z => w.1.1.val) := hi.comp (contMDiff_fst.comp hp)
  have hy : ContMDiff IZ IX ∞ (fun w : Z => w.2.1.val) := hi.comp (contMDiff_fst.comp hq)
  have h₁ : ContMDiff IZ IV ∞ (fun w : Z => w.1.2) := contMDiff_snd.comp hp
  have h₂ : ContMDiff IZ IV ∞ (fun w : Z => w.2.2) := contMDiff_snd.comp hq
  have hd : ContMDiff (ModelWithCorners.prod IX IX) IX ∞ (fun u : X×X => u.2-u.1) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    have hfst : ContDiff ℝ ∞ (Prod.fst : X×X → X) := contDiff_fst
    have hsnd : ContDiff ℝ ∞ (Prod.snd : X×X → X) := contDiff_snd
    exact (hsnd.sub hfst).contMDiff
  exact (ContMDiff.subtypeVal_comp_iff N nf).mp
    ((hx.prodMk (h₁.prodMk h₂)).prodMk (hd.comp (hx.prodMk hy)))

theorem book_actual_pair_normal_write_smooth : ContMDiff IN IZ ∞ ng := by
  have hv : ContMDiff IN IN ∞ (Subtype.val : N → N₀) := contMDiff_subtype_val
  have hp : ContMDiff IN IR ∞ (fun w : N => w.val.1) := contMDiff_fst.comp hv
  have hx : ContMDiff IN IX ∞ (fun w : N => w.val.1.1) := contMDiff_fst.comp hp
  have hn : ContMDiff IN IX ∞ (fun w : N => w.val.2) := contMDiff_snd.comp hv
  have hg : ContMDiff IN IG ∞ (fun w : N => w.val.1.2) := contMDiff_snd.comp hp
  have h₁ : ContMDiff IN IV ∞ (fun w : N => w.val.1.2.1) := contMDiff_fst.comp hg
  have h₂ : ContMDiff IN IV ∞ (fun w : N => w.val.1.2.2) := contMDiff_snd.comp hg
  have ha : ContMDiff (ModelWithCorners.prod IX IX) IX ∞ (fun u : X×X => u.1+u.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    have hfst : ContDiff ℝ ∞ (Prod.fst : X×X → X) := contDiff_fst
    have hsnd : ContDiff ℝ ∞ (Prod.snd : X×X → X) := contDiff_snd
    exact (hfst.add hsnd).contMDiff
  let q₁ (w : N) : T := ⟨w.val.1.1,w.property.1⟩
  let q₂ (w : N) : T := ⟨w.val.1.1+w.val.2,w.property.2⟩
  have hn₁ : ContMDiff IN IX ∞ q₁ := (ContMDiff.subtypeVal_comp_iff T q₁).mp hx
  have hn₂ : ContMDiff IN IX ∞ q₂ := (ContMDiff.subtypeVal_comp_iff T q₂).mp (ha.comp (hx.prodMk hn))
  exact (hn₁.prodMk h₁).prodMk (hn₂.prodMk h₂)

/-- This is the true open signed shear and its smooth inverse, not
a claimed global Euclidean product chart. -/
def bookActualPairNormalDiffeomorph : Diffeomorph IZ IN Z N ∞ :=
  ⟨⟨nf,ng,book_actual_pair_normal_left_inverse (G:=G) T,book_actual_pair_normal_right_inverse (G:=G) T⟩,
    book_actual_pair_normal_read_smooth (V:=V) T,book_actual_pair_normal_write_smooth (V:=V) T⟩

end SignedNormalDifference
end Cannas.ActualBookNearbyFree
