import CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
import CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J : Type} [Fintype I] [Fintype J]
local notation "C₀" => ((I⊕J)→ℂ)
local notation "S₀" => (StockMixedCell I J)
local notation "P₀" => ((J→ℝ)×(I→ℂ))
local notation "Iᶜ" => 𝓘(ℝ,C₀)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel J)
local notation "Iˢ" => (Iᵀ.prod 𝓘(ℝ,P₀))
local notation "Iᴾ" => (𝓡 1).prod 𝓘(ℝ,ℝ)
local instance productCircleAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J

/-- All actually uncollapsed pivot coordinates are nonzero; no
condition is imposed on any of the other complex coordinates. -/
def bookMixedPolarComplexDomain : Opens C₀ :=
  ⟨{z | ∀j : J,z (Sum.inr j)≠0},by
    have h : {z : C₀ | ∀j : J,z (Sum.inr j)≠0}=⋂ j : J,{z : C₀ | z (Sum.inr j)≠0} := by
      ext z; simp
    rw [h]
    exact isOpen_iInter_of_finite (fun j↦isOpen_ne_fun (continuous_apply (Sum.inr j)) continuous_const)⟩

omit [Fintype I] in
def bookMixedPolarFreeDomain (b : J→ℝ) : Opens S₀ :=
  ⟨{x | ∀j : J,x.2.1 j < b j},by
    have h : {x : S₀ | ∀j : J,x.2.1 j < b j}=⋂j : J,{x : S₀ | x.2.1 j < b j} := by
      ext x; simp
    rw [h]
    exact isOpen_iInter_of_finite (fun j↦isOpen_lt
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)) continuous_const)⟩

local notation "OC" => (bookMixedPolarComplexDomain (I:=I) (J:=J))
local notation "OS" => (bookMixedPolarFreeDomain (I:=I))
local notation "OC₁" => bookPolarNonzeroComplex

def bookMixedPolarComplexCoordinate (z : OC) (j : J) : OC₁ :=
  ⟨z.val (Sum.inr j),by
    intro hz
    exact z.property j (mem_singleton_iff.mp hz)⟩

omit [Fintype I] in
def bookMixedPolarFreeCoordinate (b : J→ℝ) (x : OS b) (j : J) :
    bookPolarStrictFreeDomain (b j) :=
  ⟨(x.val.1 j,x.val.2.1 j),x.property j⟩

omit [Fintype I] [Fintype J] in
/-- The literal reconstruction of the finite mixed product. Active
coordinates are unchanged even at zeros; only the actual free factors
are replaced by their true complex polar coordinates. -/
def actualBookMixedPolarWrite (b : J→ℝ) (x : S₀) : C₀ :=
  Sum.elim x.2.2 (fun j↦(x.1 j:ℂ)*(bookPolarFreeRadius (b j) (x.2.1 j):ℂ))

def bookMixedPolarWrite (b : J→ℝ) (x : OS b) : OC :=
  ⟨actualBookMixedPolarWrite b x.val,fun j hz↦
    (bookPolarFreeWrite (b j) (bookMixedPolarFreeCoordinate b x j)).property
      (mem_singleton_iff.mpr hz)⟩

def bookMixedPolarRead (b : J→ℝ) (z : OC) : OS b :=
  ⟨((fun j↦(bookPolarFreeRead (b j) (bookMixedPolarComplexCoordinate z j)).val.1),
    ((fun j↦(bookPolarFreeRead (b j) (bookMixedPolarComplexCoordinate z j)).val.2),
      fun i↦z.val (Sum.inl i))),fun j↦
      (bookPolarFreeRead (b j) (bookMixedPolarComplexCoordinate z j)).property⟩

omit [Fintype I] in
theorem bookMixedPolarRead_write (b : J→ℝ) (x : OS b) :
    bookMixedPolarRead b (bookMixedPolarWrite b x)=x := by
  have e (j : J) : bookMixedPolarComplexCoordinate (bookMixedPolarWrite b x) j =
      bookPolarFreeWrite (b j) (bookMixedPolarFreeCoordinate b x j) := Subtype.ext rfl
  have h (j : J) : (bookPolarFreeRead (b j)
      (bookMixedPolarComplexCoordinate (bookMixedPolarWrite b x) j)).val =
      (x.val.1 j,x.val.2.1 j) := by
    rw [e,bookPolarFreeRead_write]
    rfl
  apply Subtype.ext
  exact Prod.ext (funext (fun j↦congrArg Prod.fst (h j)))
    (Prod.ext (funext (fun j↦congrArg Prod.snd (h j))) rfl)

omit [Fintype I] in
theorem bookMixedPolarWrite_read (b : J→ℝ) (z : OC) :
    bookMixedPolarWrite b (bookMixedPolarRead b z)=z := by
  apply Subtype.ext
  funext k
  cases k with
  | inl i => rfl
  | inr j =>
    have h : bookMixedPolarFreeCoordinate b (bookMixedPolarRead b z) j =
        bookPolarFreeRead (b j) (bookMixedPolarComplexCoordinate z j) := Subtype.ext rfl
    change (bookPolarFreeWrite (b j) (bookMixedPolarFreeCoordinate b (bookMixedPolarRead b z) j)).val = _
    rw [h,bookPolarFreeWrite_read]
    rfl

omit [Fintype I] [Fintype J] in
/-- Same marked group action, without any chosen real angular branch. -/
theorem actualBookMixedPolarWrite_equivariant (b : J→ℝ) (a : StockMixedGroup I J) (x : S₀) :
    ∀k : I⊕J,actualBookMixedPolarWrite b (stockMixedAct a x) k =
      ((Sum.elim a.2 a.1 k : Circle):ℂ)*actualBookMixedPolarWrite b x k := by
  intro k
  cases k with
  | inl i => rfl
  | inr j =>
    change ((a.1 j*x.1 j:Circle):ℂ)*(bookPolarFreeRadius (b j) (x.2.1 j):ℂ)=
      (a.1 j:ℂ)*((x.1 j:ℂ)*(bookPolarFreeRadius (b j) (x.2.1 j):ℂ))
    rw [Circle.coe_mul,mul_assoc]

private theorem bookMixedPolarComplexCoordinate_smooth (j : J) :
    ContMDiff Iᶜ 𝓘(ℝ,ℂ) ∞ (fun z : OC↦bookMixedPolarComplexCoordinate z j) := by
  apply (ContMDiff.subtypeVal_comp_iff OC₁ _).mp
  exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I⊕J↦ℂ) (Sum.inr j)).contDiff.contMDiff.comp
    (contMDiff_subtype_val (U:=OC))

private theorem bookMixedPolarFreeCoordinate_smooth (b : J→ℝ) (j : J) :
    ContMDiff Iˢ Iᴾ ∞ (fun x : OS b↦bookMixedPolarFreeCoordinate b x j) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookPolarStrictFreeDomain (b j)) _).mp
  have hS : ContMDiff Iˢ Iˢ ∞ (Subtype.val : OS b→S₀) := contMDiff_subtype_val
  have hT : ContMDiff Iˢ (𝓡 1) ∞ (fun x : OS b↦x.val.1 j) :=
    (standardCircleProduct_eval_contMDiff J j).comp (contMDiff_fst.comp hS)
  have hP : ContMDiff Iˢ 𝓘(ℝ,P₀) ∞ (fun x : OS b↦x.val.2) := contMDiff_snd.comp hS
  let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (J→ℝ) (I→ℂ))
  exact hT.prodMk (L.contDiff.contMDiff.comp hP)

theorem bookMixedPolarRead_smooth (b : J→ℝ) :
    ContMDiff Iᶜ Iˢ ∞ (bookMixedPolarRead b (I:=I)) := by
  apply (ContMDiff.subtypeVal_comp_iff (OS b) _).mp
  let F := Subtype.val ∘ bookMixedPolarRead b (I:=I)
  change ContMDiff Iᶜ Iˢ ∞ F
  have hRead (j : J) : ContMDiff Iᶜ Iᴾ ∞
      (fun z : OC↦(bookPolarFreeRead (b j) (bookMixedPolarComplexCoordinate z j)).val) :=
    contMDiff_subtype_val.comp
      ((bookPolarFreeRead_smooth (b j)).comp (bookMixedPolarComplexCoordinate_smooth j))
  have hA : ContMDiff Iᶜ Iᵀ ∞ (fun z : OC↦(F z).1) := by
    apply standardCircleProduct_contMDiff_of_coords J Iᶜ
    exact fun j↦contMDiff_fst.comp (hRead j)
  have hL : ContMDiff Iᶜ 𝓘(ℝ,J→ℝ) ∞ (fun z : OC↦(F z).2.1) := by
    intro z
    apply contMDiffAt_pi_space.mpr
    exact fun j↦(contMDiff_snd.comp (hRead j)).contMDiffAt
  have hW : ContMDiff Iᶜ 𝓘(ℝ,I→ℂ) ∞ (fun z : OC↦(F z).2.2) := by
    intro z
    apply contMDiffAt_pi_space.mpr
    intro i
    exact (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I⊕J↦ℂ) (Sum.inl i)).contDiff.contMDiff).comp
      (contMDiff_subtype_val (U:=OC))).contMDiffAt
  exact hA.prodMk ((contMDiff_prod_module_iff (fun z : OC↦(F z).2)).mpr ⟨hL,hW⟩)

theorem bookMixedPolarWrite_smooth (b : J→ℝ) :
    ContMDiff Iˢ Iᶜ ∞ (bookMixedPolarWrite b (I:=I)) := by
  apply (ContMDiff.subtypeVal_comp_iff OC _).mp
  intro x
  apply contMDiffAt_pi_space.mpr
  intro k
  cases k with
  | inr j =>
    have hZ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Subtype.val : OC₁→ℂ) := contMDiff_subtype_val
    have hR : ContMDiff Iˢ Iᴾ ∞ (fun z : OS b↦bookMixedPolarFreeCoordinate b z j) :=
      bookMixedPolarFreeCoordinate_smooth b j
    exact (hZ.comp ((bookPolarFreeWrite_smooth (b j)).comp hR)).contMDiffAt
  | inl i =>
    let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I↦ℂ) i).comp
      (ContinuousLinearMap.snd ℝ (J→ℝ) (I→ℂ))
    exact (L.contDiff.contMDiff.comp (contMDiff_snd.comp
      (contMDiff_subtype_val (U:=OS b) (I:=Iˢ)))).contMDiffAt

/-- One actual finite open-subtype native diffeomorphism on the SAME
stock mixed model used by the relative-seam theorem. -/
def bookMixedPolarDiffeomorph (b : J→ℝ) : Diffeomorph Iˢ Iᶜ (OS b) OC ∞ where
  toFun := bookMixedPolarWrite b
  invFun := bookMixedPolarRead b
  left_inv := bookMixedPolarRead_write b
  right_inv := bookMixedPolarWrite_read b
  contMDiff_toFun := bookMixedPolarWrite_smooth b
  contMDiff_invFun := bookMixedPolarRead_smooth b

end CannasHarness.Chapter28ActualBookFiniteMixedPolar
