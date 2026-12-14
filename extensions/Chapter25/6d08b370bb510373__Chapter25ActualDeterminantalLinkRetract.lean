import Mathlib.Analysis.Complex.Basic

/-! A genuine finite-dimensional constituent of the noncentral
reducible SU(2) genus-three flat-moduli local model: the determinantal
link retracts onto a literal unit two-sphere by Hermitian projection.
No gauge slice theorem or finite-orbifold conclusion is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25Conifold

abbrev Row := ℂ × ℂ
abbrev Mat := Row × Row
abbrev Space3 := ℝ × ℝ × ℝ

def determinant (m : Mat) : ℂ :=
  m.1.1 * m.2.2 - m.1.2 * m.2.1

def rowSquare (r : Row) : ℝ := Complex.normSq r.1 + Complex.normSq r.2

def frobSquare (m : Mat) : ℝ := rowSquare m.1 + rowSquare m.2

def sphereSquare (p : Space3) : ℝ := p.1^2 + p.2.1^2 + p.2.2^2

def matrixCone : Set Mat := {m | determinant m = 0}
def matrixLink : Set Mat := {m | determinant m = 0 ∧ frobSquare m = 1}
def unitSphereTwo : Set Space3 := {p | sphereSquare p = 1}

theorem determinant_continuous : Continuous determinant := by
  unfold determinant
  fun_prop

theorem rowSquare_continuous : Continuous rowSquare :=
  (Complex.continuous_normSq.comp continuous_fst).add
    (Complex.continuous_normSq.comp continuous_snd)

theorem frobSquare_continuous : Continuous frobSquare :=
  (rowSquare_continuous.comp continuous_fst).add
    (rowSquare_continuous.comp continuous_snd)

theorem matrixLink_closed : IsClosed matrixLink :=
  (isClosed_singleton.preimage determinant_continuous).inter
    (isClosed_singleton.preimage frobSquare_continuous)

def hermitianOffdiag (m : Mat) : ℂ := m.1.1 * conj m.2.1 + m.1.2 * conj m.2.2

def gramCoordinates (m : Mat) : Space3 :=
  (2 * (hermitianOffdiag m).re,
    2 * (hermitianOffdiag m).im,
    rowSquare m.1 - rowSquare m.2)

theorem gramCoordinates_continuous : Continuous gramCoordinates := by
  have he : Continuous hermitianOffdiag :=
    (continuous_fst.fst.mul (Complex.continuous_conj.comp continuous_snd.fst)).add
      (continuous_fst.snd.mul (Complex.continuous_conj.comp continuous_snd.snd))
  exact (continuous_const.mul (Complex.continuous_re.comp he)).prodMk <|
    (continuous_const.mul (Complex.continuous_im.comp he)).prodMk
      ((rowSquare_continuous.comp continuous_fst).sub (rowSquare_continuous.comp continuous_snd))

theorem gramCoordinates_square (m : Mat) :
    sphereSquare (gramCoordinates m) = frobSquare m ^ 2 - 4 * Complex.normSq (determinant m) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  simp only [sphereSquare,gramCoordinates,frobSquare,rowSquare,hermitianOffdiag,determinant,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem gramCoordinates_mapsTo : MapsTo gramCoordinates matrixLink unitSphereTwo := by
  intro m hm
  change sphereSquare (gramCoordinates m) = 1
  change determinant m = 0 ∧ frobSquare m = 1 at hm
  rw [gramCoordinates_square,hm.1,hm.2,Complex.normSq_zero]
  norm_num

private def complexCoords (x y : ℝ) : ℂ := ⟨x,y⟩
private theorem continuous_complexCoords : Continuous (fun p : ℝ × ℝ => complexCoords p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous

def projectionMatrix (p : Space3) : Mat :=
  ((complexCoords ((1+p.2.2)/2) 0,complexCoords (p.1/2) (p.2.1/2)),
    (complexCoords (p.1/2) (-p.2.1/2),complexCoords ((1-p.2.2)/2) 0))

theorem projectionMatrix_continuous : Continuous projectionMatrix := by
  have hc₁ : Continuous (fun p : Space3 => complexCoords ((1+p.2.2)/2) 0) :=
    continuous_complexCoords.comp <| ((continuous_const.add continuous_snd.snd).div_const 2).prodMk
      continuous_const
  have hc₂ : Continuous (fun p : Space3 => complexCoords (p.1/2) (p.2.1/2)) :=
    continuous_complexCoords.comp <| (continuous_fst.div_const 2).prodMk
      (continuous_snd.fst.div_const 2)
  have hc₃ : Continuous (fun p : Space3 => complexCoords (p.1/2) (-p.2.1/2)) :=
    continuous_complexCoords.comp <| (continuous_fst.div_const 2).prodMk
      (continuous_snd.fst.neg.div_const 2)
  have hc₄ : Continuous (fun p : Space3 => complexCoords ((1-p.2.2)/2) 0) :=
    continuous_complexCoords.comp <| ((continuous_const.sub continuous_snd.snd).div_const 2).prodMk
      continuous_const
  exact (hc₁.prodMk hc₂).prodMk (hc₃.prodMk hc₄)

theorem projectionMatrix_determinant (p : Space3) :
    determinant (projectionMatrix p) = complexCoords ((1-sphereSquare p)/4) 0 := by
  obtain ⟨x,y,z⟩ := p
  apply Complex.ext <;>
    simp only [determinant,projectionMatrix,complexCoords,sphereSquare,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem projectionMatrix_frob (p : Space3) :
    frobSquare (projectionMatrix p) = (1+sphereSquare p)/2 := by
  obtain ⟨x,y,z⟩ := p
  simp only [frobSquare,rowSquare,projectionMatrix,complexCoords,sphereSquare,Complex.normSq_apply]
  ring

theorem projectionMatrix_mapsTo : MapsTo projectionMatrix unitSphereTwo matrixLink := by
  intro p hp
  change sphereSquare p = 1 at hp
  refine ⟨?_,?_⟩
  · rw [projectionMatrix_determinant,hp]

    have he : ((1:ℝ) - 1)/4 = 0 := by norm_num
    rw [he]
    rfl
  · rw [projectionMatrix_frob,hp]

    norm_num

theorem gramCoordinates_projectionMatrix (p : Space3) :
    gramCoordinates (projectionMatrix p) = p := by
  obtain ⟨x,y,z⟩ := p
  apply Prod.ext
  · simp only [gramCoordinates,projectionMatrix,hermitianOffdiag,complexCoords,
      Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  · apply Prod.ext
    · simp only [gramCoordinates,projectionMatrix,hermitianOffdiag,complexCoords,
        Complex.add_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
    · simp only [gramCoordinates,projectionMatrix,rowSquare,complexCoords,Complex.normSq_apply]
      ring

def linkToSphere (m : matrixLink) : unitSphereTwo :=
  ⟨gramCoordinates m.val,gramCoordinates_mapsTo m.property⟩

def sphereToLink (p : unitSphereTwo) : matrixLink :=
  ⟨projectionMatrix p.val,projectionMatrix_mapsTo p.property⟩

theorem linkToSphere_continuous : Continuous linkToSphere :=
  (gramCoordinates_continuous.comp continuous_subtype_val).subtype_mk _

theorem sphereToLink_continuous : Continuous sphereToLink :=
  (projectionMatrix_continuous.comp continuous_subtype_val).subtype_mk _

theorem linkRetractsOntoSphere : LeftInverse linkToSphere sphereToLink :=
  fun p => Subtype.ext (gramCoordinates_projectionMatrix p.val)

theorem actualDeterminantalLink_sphere_retract :
    ∃ (s : unitSphereTwo → matrixLink) (r : matrixLink → unitSphereTwo),
      Continuous s ∧ Continuous r ∧ r ∘ s = id :=
  ⟨sphereToLink,linkToSphere,sphereToLink_continuous,linkToSphere_continuous,
    funext linkRetractsOntoSphere⟩

#print axioms matrixLink_closed
#print axioms gramCoordinates_square
#print axioms projectionMatrix_determinant
#print axioms projectionMatrix_frob
#print axioms gramCoordinates_projectionMatrix
#print axioms actualDeterminantalLink_sphere_retract
end CannasHarness.Smooth.Ch25Conifold
