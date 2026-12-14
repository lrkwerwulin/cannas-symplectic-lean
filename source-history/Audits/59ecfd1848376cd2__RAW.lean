import CannasHarness.Chapter25ActualSU2CorrectedMirrorFirstJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2CorrectedMirror

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def X (w : ℂ) : M := !![0,w;-star w,0]
private def orig (z : Circle) (u v : ℂ) (t : ℝ) : Fin 3 → S × S :=
  ![(stockCircleTorus z,1),(rationalSU2Path u t,rationalSU2Path v t),
    (rationalSU2Path u t,rationalSU2Path (-v) t)]
private def corr (z : Circle) (u v : ℂ) (t : ℝ) : Fin 3 → S × S :=
  ![(stockCircleTorus z,1),(rationalSU2Path u t,rationalSU2Path v t),
    (rationalSU2Path v t*rationalSU2Path u t*(rationalSU2Path v t)⁻¹,
     (rationalSU2Path v t)⁻¹)]
private def J (u v : ℂ) : Fin 3 → M × M := ![(0,0),(X u,X v),(X u,X (-v))]

theorem literal_mirror_exact_word_and_all_real_first_jets (z : Circle) (u v : ℂ) :
    (∀ t : ℝ, genusThreeCommRelator (corr z u v t) = 1) ∧
    (∀ (k : Fin 3) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => ((corr z u v t k).1).val i j) ((J u v k).1 i j) 0 ∧
      HasDerivAt (fun t : ℝ => ((corr z u v t k).2).val i j) ((J u v k).2 i j) 0 ∧
      HasDerivAt (fun t : ℝ => ((orig z u v t k).1).val i j) ((J u v k).1 i j) 0 ∧
      HasDerivAt (fun t : ℝ => ((orig z u v t k).2).val i j) ((J u v k).2 i j) 0) := by
  exact ⟨correctedMirrorTuple_exact_relator z u v,correctedMirrorTuple_same_firstJet z u v⟩

theorem literal_mirror_second_order_native_difference (u v : ℂ) (t : ℝ) :
    let A := rationalSU2Path u t
    let B := rationalSU2Path v t
    (B*A*B⁻¹).val - A.val =
      t^2 • ((su2CommNormalizer t u*su2CommNormalizer t v) •
        ((X v*X u-X u*X v)*(B⁻¹).val)) := by
  exact correctedMirrorGenerator_diff_exact u v t

#print axioms literal_mirror_exact_word_and_all_real_first_jets
#print axioms literal_mirror_second_order_native_difference
end CannasHarness.Independent.Ch25SU2CorrectedMirror
