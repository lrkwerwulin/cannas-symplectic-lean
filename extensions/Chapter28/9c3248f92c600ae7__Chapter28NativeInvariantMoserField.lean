import CannasHarness.Chapter28InvariantRadialPrimitive
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The true uniquely solved native Moser field. Uniform invertibility
near the origin is DERIVED for a whole time neighborhood of [0,1].
The actual inverse is C-infinity and exact covariance follows from
uniqueness. No vector field, inverse, regular-pencil or flow input is
added to the raw-original construction in the subsequent module. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeInvariantMoserField
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
open CannasHarness.Chapter28InvariantRadialPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Literal affine interpolation of the ORIGINAL value at zero and the
actual varying pulled-back form; its coefficients are not new data. -/
def pencilFlat (W : E → Alt2) (q : ℝ × E) : BilinearForm E :=
  (1-q.1) • twoToBilin (W 0) + q.1 • twoToBilin (W q.2)

theorem pencilFlat_center (W : E → Alt2) (t : ℝ) : pencilFlat W (t,0) = twoToBilin (W 0) := by
  ext a b
  simp only [pencilFlat,add_apply,smul_apply,smul_eq_mul]
  ring

theorem pencilFlat_smooth {U : Set E} (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (pencilFlat W) (univ ×ˢ U) := by
  letI : IsBoundedSMul ℝ (BilinearForm E) :=
    IsBoundedSMul.of_norm_smul_le fun r x ↦ opNorm_smul_le r x
  have hT : ContDiff ℝ ∞ (twoToBilin (F := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Alt2) (F := BilinearForm E) (twoToBilin (F := E))
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ twoToBilin (W q.2)) (univ ×ˢ U) :=
    hT.comp_contDiffOn (hW.comp contDiff_snd.contDiffOn (fun q (hq : q ∈ univ ×ˢ U) ↦ hq.2))
  exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul contDiffOn_const).add
    (contDiff_fst.contDiffOn.smul hB)

/-- Actual inverse-duality formula, totalized by Mathlib's native inverse
outside the invertible locus. All claims below use the proved locus. -/
def nativeMoserVector (W : E → Alt2) (q : ℝ × E) : E :=
  (pencilFlat W q).inverse (-invariantPrimitive W q.2)

theorem nativeMoserVector_origin (W : E → Alt2) (t : ℝ) : nativeMoserVector W (t,0) = 0 := by
  simp [nativeMoserVector,invariantPrimitive_center]

variable [FiniteDimensional ℝ E]

/-- Finite-dimensional actual continuous duality, with no chosen inverse. -/
def bijectiveDualEquiv (A : BilinearForm E) (hA : Function.Bijective A) : E ≃L[ℝ] Dual E :=
  (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv

@[simp] theorem bijectiveDualEquiv_coe (A : BilinearForm E) (hA : Function.Bijective A) :
    (bijectiveDualEquiv A hA : BilinearForm E) = A := rfl

theorem nondegenerate_twoForm_bijective (A : Alt2)
    (hA : ∀ a : E, (∀ b : E, A ![a,b] = 0) → a = 0) : Function.Bijective (twoToBilin A) := by
  have hinj : Function.Injective (twoToBilin A) := by
    apply (injective_iff_map_eq_zero (twoToBilin A)).mpr
    intro a ha
    apply hA a
    intro b
    simpa only [twoToBilin_apply,zero_apply] using congrArg (fun q : Dual E ↦ q b) ha
  refine ⟨hinj,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ E = Module.finrank ℝ (Dual E) from
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq)).mp hinj

theorem nativeMoserVector_equation (W : E → Alt2) (q : ℝ × E)
    (hreg : Function.Bijective (pencilFlat W q)) :
    pencilFlat W q (nativeMoserVector W q) = -invariantPrimitive W q.2 := by
  let L := bijectiveDualEquiv (pencilFlat W q) hreg
  have hL : (L : BilinearForm E) = pencilFlat W q := rfl
  have hInv : (pencilFlat W q).inverse = L.symm := by
    rw [← hL,ContinuousLinearMap.inverse_equiv]
  unfold nativeMoserVector
  rw [hInv,← hL]
  exact L.apply_symm_apply _

/-- C-infinity of the ACTUAL native inverse-duality solution, not smoothness
of a selected pointwise witness assumed as additional data. -/
theorem nativeMoserVector_smooth {U : Set E} (W : E → Alt2)
    (hW : ContDiffOn ℝ ∞ W U) (hα : ContDiffOn ℝ ∞ (invariantPrimitive W) U)
    (hreg : ∀ q ∈ Ioo (-1 : ℝ) 2 ×ˢ U, Function.Bijective (pencilFlat W q)) :
    ContDiffOn ℝ ∞ (nativeMoserVector W) (Ioo (-1 : ℝ) 2 ×ˢ U) := by
  let S := Ioo (-1 : ℝ) 2 ×ˢ U
  have hP : ContDiffOn ℝ ∞ (pencilFlat W) S :=
    (pencilFlat_smooth W hW).mono (fun _ hq ↦ ⟨mem_univ _,hq.2⟩)
  have hInv : ContDiffOn ℝ ∞ (fun q ↦ (pencilFlat W q).inverse) S := by
    intro q hq
    exact (contDiffAt_map_inverse (bijectiveDualEquiv (pencilFlat W q) (hreg q hq))).comp_contDiffWithinAt q (hP q hq)
  exact hInv.clm_apply ((hα.comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)).neg)

/-- A single true open neighborhood works for ALL times in [-1,2],
strictly beyond both endpoints of the desired Moser interval. The
nondegeneracy premise concerns ONLY the actual value at the origin. -/
theorem exists_uniform_regular_pencil {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U)
    (hNon : ∀ a : E, (∀ b : E, W 0 ![a,b] = 0) → a = 0) :
    ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧ V ⊆ U ∧
      ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ V, Function.Bijective (pencilFlat W (t,x)) := by
  let e := bijectiveDualEquiv (twoToBilin (W 0)) (nondegenerate_twoForm_bijective (W 0) hNon)
  let A : ℝ × E → E →L[ℝ] E := fun q ↦ e.symm.toContinuousLinearMap.comp (pencilFlat W q)
  let T : Set (ℝ × E) := univ ×ˢ U
  have hA : ContDiffOn ℝ ∞ A T := contDiffOn_const.clm_comp (pencilFlat_smooth W hW)
  let O := T ∩ A ⁻¹' {a : E →L[ℝ] E | IsUnit a}
  have hO : IsOpen O := hA.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hU) Units.isOpen
  have hLine : Icc (-1 : ℝ) 2 ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨t,x⟩ ⟨_ht,hx⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst x
    refine ⟨⟨mem_univ _,h0⟩,?_⟩
    change IsUnit (A (t,0))
    have he : (e : BilinearForm E) = twoToBilin (W 0) := rfl
    have hId : A (t,0) = 1 := by
      change e.symm.toContinuousLinearMap.comp (pencilFlat W (t,0)) = 1
      rw [pencilFlat_center,← he]
      ext v
      exact e.symm_apply_apply v
    rw [hId]
    exact isUnit_one
  obtain ⟨S,V,_hS,hV,hIS,h0V,hSV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO hLine
  refine ⟨V ∩ U,hV.inter hU,⟨h0V (mem_singleton 0),h0⟩,inter_subset_right,?_⟩
  intro t ht x hx
  have hUnit : IsUnit (A (t,x)) := (hSV ⟨hIS ht,hx.1⟩).2
  have hBij := ContinuousLinearMap.isUnit_iff_bijective.mp hUnit
  refine ⟨fun a b hab ↦ hBij.1 (congrArg e.symm hab),?_⟩
  intro α
  obtain ⟨v,hv⟩ := hBij.2 (e.symm α)
  exact ⟨v,e.symm.injective hv⟩

omit [FiniteDimensional ℝ E] in
theorem pencilFlat_covariant {G : Type*} [Group G] (R : G →* (E ≃L[ℝ] E))
    (W : E → Alt2) (g : G) (x : E) (t : ℝ)
    (h0 : ∀ a b : E, W 0 ![R g a,R g b] = W 0 ![a,b])
    (hx : ∀ a b : E, W (R g x) ![R g a,R g b] = W x ![a,b]) (a b : E) :
    pencilFlat W (t,R g x) (R g a) (R g b) = pencilFlat W (t,x) a b := by
  simp only [pencilFlat,add_apply,smul_apply,smul_eq_mul,twoToBilin_apply,h0,hx]

/-- Exact group covariance of the uniquely solved ACTUAL Moser vector. -/
theorem nativeMoserVector_covariant {G : Type*} [Group G] (R : G →* (E ≃L[ℝ] E))
    (W : E → Alt2) (g : G) (x : E) (t : ℝ)
    (hreg : Function.Bijective (pencilFlat W (t,x)))
    (hreg' : Function.Bijective (pencilFlat W (t,R g x)))
    (hP : ∀ a b : E, pencilFlat W (t,R g x) (R g a) (R g b) = pencilFlat W (t,x) a b)
    (hα : ∀ a : E, invariantPrimitive W (R g x) (R g a) = invariantPrimitive W x a) :
    R g (nativeMoserVector W (t,x)) = nativeMoserVector W (t,R g x) := by
  apply hreg'.1
  ext w
  obtain ⟨v,rfl⟩ := (R g).surjective w
  rw [hP,nativeMoserVector_equation W (t,x) hreg,
    nativeMoserVector_equation W (t,R g x) hreg']
  simp only [neg_apply,hα]

end CannasHarness.Chapter28NativeInvariantMoserField
