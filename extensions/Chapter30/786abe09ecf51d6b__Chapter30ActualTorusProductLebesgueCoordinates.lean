import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact measure-preserving Euclidean chart conversion on the raw
native split base×moment coordinates. In particular no determinant
constant may be silently dropped in the future Tonelli calculation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5700000
noncomputable section
open Set Function Module MeasureTheory
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {K I A : Type*} [Fintype K] [Fintype I] [Fintype A]
local notation "E" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "V" => EuclideanSpace ℝ A

private def bookActualSplitLinearCoordinates :
    ((K→ℝ) × (I→ℝ)) ≃ₗ[ℝ] ((K⊕I)→ℝ) where
  toEquiv := (Equiv.sumPiEquivProdPi (fun _ : K⊕I => ℝ)).symm
  map_add' x y := by funext j; cases j <;> rfl
  map_smul' a x := by funext j; cases j <;> rfl

/-- Split raw Pi coordinates and genuine Euclidean ambient
coordinates, using precisely the given coordinate reindexing. -/
def bookActualTorusProductEuclideanCoordinates (e : A≃K⊕I) : (E×Y)≃L[ℝ]V :=
  ((((WithLp.linearEquiv 2 ℝ (K→ℝ)).prodCongr (LinearEquiv.refl ℝ Y)).trans
    bookActualSplitLinearCoordinates).trans
      ((LinearEquiv.piCongrLeft ℝ (fun _ : K⊕I => ℝ) e).symm.trans
        (WithLp.linearEquiv 2 ℝ (A→ℝ)).symm)).toContinuousLinearEquiv

theorem book_actual_torus_product_euclidean_coordinates_apply
    (e : A≃K⊕I) (x : E×Y) (j : A) :
    (bookActualTorusProductEuclideanCoordinates e x) j=
      Sum.elim (fun i => x.1 i) x.2 (e j) := rfl

theorem book_actual_torus_product_euclidean_coordinates_inverse_base
    (e : A≃K⊕I) (w : V) (i : K) :
    ((bookActualTorusProductEuclideanCoordinates e).symm w).1 i=w (e.symm (Sum.inl i)) := by
  let L := bookActualTorusProductEuclideanCoordinates e
  have h := book_actual_torus_product_euclidean_coordinates_apply e (L.symm w) (e.symm (Sum.inl i))
  change L (L.symm w) (e.symm (Sum.inl i))=Sum.elim (fun j => (L.symm w).1 j)
    (L.symm w).2 (e (e.symm (Sum.inl i))) at h
  rw [L.apply_symm_apply,e.apply_symm_apply] at h
  exact h.symm

theorem book_actual_torus_product_euclidean_coordinates_inverse_moment
    (e : A≃K⊕I) (w : V) (i : I) :
    ((bookActualTorusProductEuclideanCoordinates e).symm w).2 i=w (e.symm (Sum.inr i)) := by
  let L := bookActualTorusProductEuclideanCoordinates e
  have h := book_actual_torus_product_euclidean_coordinates_apply e (L.symm w) (e.symm (Sum.inr i))
  change L (L.symm w) (e.symm (Sum.inr i))=Sum.elim (fun j => (L.symm w).1 j)
    (L.symm w).2 (e (e.symm (Sum.inr i))) at h
  rw [L.apply_symm_apply,e.apply_symm_apply] at h
  exact h.symm

/-- Exactly the product Lebesgue measure, without a free scale
factor, in the physical moment-coordinate stock normalization. -/
theorem book_actual_torus_product_euclidean_volume
    (e : A≃K⊕I) :
    MeasurePreserving (bookActualTorusProductEuclideanCoordinates e)
      ((volume : Measure E).prod (volume : Measure Y)) (volume : Measure V) := by
  let ofl : E×Y→(K→ℝ)×Y := Prod.map (@WithLp.ofLp 2 (K→ℝ)) id
  have h₁ : MeasurePreserving ofl ((volume : Measure E).prod (volume : Measure Y)) volume := by
    change MeasurePreserving (Prod.map (@WithLp.ofLp 2 (K→ℝ)) id) _ _
    exact (PiLp.volume_preserving_ofLp K).prod (MeasurePreserving.id (volume : Measure Y))
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : K⊕I => ℝ)
  have h₃ := (volume_measurePreserving_piCongrLeft (fun _ : K⊕I => ℝ) e).symm
  have h₄ := PiLp.volume_preserving_toLp A
  change MeasurePreserving ((@WithLp.toLp 2 (A→ℝ)) ∘
    (MeasurableEquiv.piCongrLeft (fun _ : K⊕I => ℝ) e).symm ∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : K⊕I => ℝ)).symm ∘ ofl) _ _
  exact h₄.comp (h₃.comp (h₂.comp h₁))

#print axioms book_actual_torus_product_euclidean_coordinates_apply
#print axioms book_actual_torus_product_euclidean_coordinates_inverse_base
#print axioms book_actual_torus_product_euclidean_coordinates_inverse_moment
#print axioms book_actual_torus_product_euclidean_volume
end CannasHarness.Smooth.Ch30BookCircle
