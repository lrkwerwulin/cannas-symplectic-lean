import CannasHarness.Chapter30ActualTorusProductLebesgueCoordinates
import CannasHarness.Chapter30ActualLiouvilleArcJacobian
import CannasHarness.Chapter30ActualCouplingTorusPointPolynomial

/-! The basis used in Tonelli is the literal pullback of the
Liouville Euclidean basis by the precisely measure-preserving
coordinate linear equivalence. Its vertical indices are counted
exactly, and not simply specified as part of a theorem hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Manifold Module
namespace CannasHarness.Smooth.Ch30BookCircle

variable {K I : Type*} [Fintype K] [Fintype I] {n : ℕ}
local notation "F" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => F×Y
local notation "V" => RealCoordinates (2*n)

def bookNativePhysicalPairIndex (n : ℕ) : PairIndex n≃Fin (2*n) :=
  Fintype.equivFinOfCardEq (by simp [PairIndex,mul_comm])

def bookNativePhysicalSplitBasis (e : Fin (2*n)≃K⊕I) : Basis (PairIndex n) ℝ H :=
  ((bookLiouvilleStandardBasis n).reindex (bookNativePhysicalPairIndex n).symm).map
    (bookActualTorusProductEuclideanCoordinates e).symm.toLinearEquiv

def bookNativePhysicalVerticalIndexMap (e : Fin (2*n)≃K⊕I) : I ↪ PairIndex n :=
  ⟨fun i => (bookNativePhysicalPairIndex n).symm (e.symm (Sum.inr i)),
    (bookNativePhysicalPairIndex n).symm.injective.comp (e.symm.injective.comp Sum.inr_injective)⟩

def bookNativePhysicalVerticalIndices (e : Fin (2*n)≃K⊕I) : Finset (PairIndex n) :=
  Finset.univ.map (bookNativePhysicalVerticalIndexMap e)

omit [Fintype K] in
theorem book_native_physical_vertical_indices_card (e : Fin (2*n)≃K⊕I) :
    (bookNativePhysicalVerticalIndices e).card=Fintype.card I := by
  rw [bookNativePhysicalVerticalIndices,Finset.card_map,Finset.card_univ]

theorem book_native_physical_vertical_basis (e : Fin (2*n)≃K⊕I) :
    ∀ j∈bookNativePhysicalVerticalIndices e,(bookNativePhysicalSplitBasis e j).1=0 := by
  classical
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  have hB : bookNativePhysicalSplitBasis e (bookNativePhysicalVerticalIndexMap e i)=
      (bookActualTorusProductEuclideanCoordinates e).symm
        (EuclideanSpace.single (e.symm (Sum.inr i)) 1) := by
    simp [bookNativePhysicalSplitBasis,bookNativePhysicalVerticalIndexMap,bookLiouvilleStandardBasis,
      EuclideanSpace.basisFun_apply]
  rw [hB]
  ext k
  rw [book_actual_torus_product_euclidean_coordinates_inverse_base]
  rw [PiLp.single_apply]
  exact if_neg (fun h => Sum.inl_ne_inr (e.symm.injective h))

theorem book_native_physical_split_basis_det (e : Fin (2*n)≃K⊕I)
    (A : H [⋀^Fin 2]→L[ℝ]ℝ) :
    (LinearMap.BilinForm.toMatrix (bookNativePhysicalSplitBasis e)
      (bookNativeCouplingTensorBilin (E:=H) A)).det=
    (bookLiouvilleSkew (bookLiouvilleStandardBasis n)
      (A.compContinuousLinearMap ((bookActualTorusProductEuclideanCoordinates e).symm : V→L[ℝ]H))).det := by
  classical
  let s := bookNativePhysicalPairIndex n
  let L := (bookActualTorusProductEuclideanCoordinates e).symm
  let K₀ := bookLiouvilleSkew (bookLiouvilleStandardBasis n)
    (A.compContinuousLinearMap (L : V→L[ℝ]H))
  have hM : LinearMap.BilinForm.toMatrix (bookNativePhysicalSplitBasis e)
      (bookNativeCouplingTensorBilin (E:=H) A)=Matrix.reindex s.symm s.symm K₀ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,book_native_coupling_tensor_bilin_eval,Matrix.reindex_apply]
    change A ![bookNativePhysicalSplitBasis e i,bookNativePhysicalSplitBasis e j] =
      (A.compContinuousLinearMap (L : V→L[ℝ]H)) ![bookLiouvilleStandardBasis n (s i),bookLiouvilleStandardBasis n (s j)]
    have hB (j' : PairIndex n) : bookNativePhysicalSplitBasis e j'=L (bookLiouvilleStandardBasis n (s j')) := by
      simp [bookNativePhysicalSplitBasis,L,s]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hB i,hB j]
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [hM,Matrix.det_reindex_self]

#print axioms book_native_physical_vertical_indices_card
#print axioms book_native_physical_vertical_basis
#print axioms book_native_physical_split_basis_det
end CannasHarness.Smooth.Ch30BookCircle
