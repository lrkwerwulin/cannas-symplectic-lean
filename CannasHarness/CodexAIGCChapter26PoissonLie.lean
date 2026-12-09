import CannasHarness.CodexAIGCChapter26PoissonJacobi
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! §26.1, PDF172:b007–009: the Poisson Lie algebra of native smooth
functions, with the actual smooth scalar carrier and geometric bracket. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HamiltonianExact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A" => C^∞⟮IE,M; IR,ℝ⟯

/-- A tag ensures that this bracket is the geometric Poisson bracket,
not the associative commutator on the pointwise function ring. -/
def Ch26PoissonFunctions (_w : SymplecticForm E M) := A

def Ch26PoissonFunctions.toSmooth {w : SymplecticForm E M} (f : Ch26PoissonFunctions w) : A := f

private def asHamiltonian (f : A) : SmoothHamiltonians E M := ⟨f,f.contMDiff⟩

instance ch26PoissonAddGroup (w : SymplecticForm E M) :
    AddCommGroup (Ch26PoissonFunctions w) :=
  inferInstanceAs (AddCommGroup A)

instance ch26PoissonModule (w : SymplecticForm E M) :
    Module ℝ (Ch26PoissonFunctions w) :=
  inferInstanceAs (Module ℝ A)

private theorem poisson_swap (w : SymplecticForm E M) (f g : M → ℝ) (p : M) :
    poissonBracket w f g p = -poissonBracket w g f p := by
  let u : E := hamiltonianVector w f p
  let v : E := hamiltonianVector w g p
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  change W ![u,v] = -W ![v,u]
  have h := W.toAlternatingMap.map_swap (v := ![v,u]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have he : ![v,u] ∘ (Equiv.swap (0 : Fin 2) 1) = ![u,v] := by
    ext i; fin_cases i <;> simp
  rw [he] at h
  exact h

private theorem poisson_add_first (w : SymplecticForm E M) (f g : A) (k : M → ℝ) (p : M) :
    poissonBracket w (f + g : A) k p = poissonBracket w f k p + poissonBracket w g k p := by
  change poissonBracket w (asHamiltonian (f+g)).1 k p =
    poissonBracket w (asHamiltonian f).1 k p + poissonBracket w (asHamiltonian g).1 k p
  rw [ch26PoissonBracket_eq_differential w (asHamiltonian (f+g)) k p,
    ch26PoissonBracket_eq_differential w (asHamiltonian f) k p,
    ch26PoissonBracket_eq_differential w (asHamiltonian g) k p]
  let v : E := hamiltonianVector w k p
  let D : (M → ℝ) → E →L[ℝ] ℝ := fun f => mfderiv IE IR f p
  change D (fun q => f q + g q) v = D f v + D g v
  have hf := f.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hg := g.contMDiff.mdifferentiableAt (x := p) (by simp)
  have h := mfderiv_add hf hg
  exact DFunLike.congr_fun (show D (fun q => f q + g q) = D f + D g from h) v

private theorem poisson_smul_first (w : SymplecticForm E M) (r : ℝ) (f : A) (k : M → ℝ) (p : M) :
    poissonBracket w (r • f : A) k p = r * poissonBracket w f k p := by
  change poissonBracket w (asHamiltonian (r • f)).1 k p =
    r * poissonBracket w (asHamiltonian f).1 k p
  rw [ch26PoissonBracket_eq_differential w (asHamiltonian (r • f)) k p,
    ch26PoissonBracket_eq_differential w (asHamiltonian f) k p]
  let v : E := hamiltonianVector w k p
  let D : (M → ℝ) → E →L[ℝ] ℝ := fun f => mfderiv IE IR f p
  let L : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  change D (L ∘ f) v = r * D f v
  have hf := f.contMDiff.mdifferentiableAt (x := p) (by simp)
  have h := mfderiv_comp p L.differentiableAt.mdifferentiableAt hf
  rw [mfderiv_eq_fderiv,L.fderiv] at h
  exact DFunLike.congr_fun (show D (L ∘ f) = L.comp (D f) from h) v

/-- The actual Poisson expression gives a smooth function. -/
def ch26PoissonOp (w : SymplecticForm E M) (f g : Ch26PoissonFunctions w) :
    Ch26PoissonFunctions w :=
  (⟨poissonBracket w f.toSmooth g.toSmooth,
    ch26PoissonBracket_smooth w (asHamiltonian f.toSmooth) (asHamiltonian g.toSmooth)⟩ : A)

instance ch26PoissonLieRing (w : SymplecticForm E M) :
    LieRing (Ch26PoissonFunctions w) where
  toAddCommGroup := ch26PoissonAddGroup w
  bracket := ch26PoissonOp w
  add_lie := by
    intro f g k
    apply ContMDiffMap.ext
    intro p
    exact poisson_add_first w f.toSmooth g.toSmooth k.toSmooth p
  lie_add := by
    intro f g k
    apply ContMDiffMap.ext
    intro p
    change poissonBracket w f.toSmooth (g.toSmooth + k.toSmooth : A) p =
      poissonBracket w f.toSmooth g.toSmooth p + poissonBracket w f.toSmooth k.toSmooth p
    rw [poisson_swap w f.toSmooth (g.toSmooth + k.toSmooth : A) p, poisson_add_first,
      poisson_swap w f.toSmooth g.toSmooth p, poisson_swap w f.toSmooth k.toSmooth p]
    abel
  lie_self := by
    intro f
    apply ContMDiffMap.ext
    intro p
    change poissonBracket w f.toSmooth f.toSmooth p = 0
    linarith [poisson_swap w f.toSmooth f.toSmooth p]
  leibniz_lie := by
    intro f g k
    apply ContMDiffMap.ext
    intro p
    let x := f.toSmooth
    let y := g.toSmooth
    let z := k.toSmooth
    change poissonBracket w x (poissonBracket w y z) p =
      poissonBracket w (poissonBracket w x y) z p + poissonBracket w y (poissonBracket w x z) p
    have h := ch26PoissonJacobi w x y z x.contMDiff y.contMDiff z.contMDiff p
    dsimp only at h
    have hEq : poissonBracket w z x = -(poissonBracket w x z) := by
      funext q
      exact poisson_swap w z x q
    have h' : poissonBracket w y (poissonBracket w z x) p =
        -poissonBracket w y (poissonBracket w x z) p := by
      rw [poisson_swap w y (poissonBracket w z x) p,
        poisson_swap w y (poissonBracket w x z) p, neg_neg]
      let a : A := ⟨poissonBracket w x z, ch26PoissonBracket_smooth w (asHamiltonian x) (asHamiltonian z)⟩
      have hna : poissonBracket w z x = ((-1 : ℝ) • a : A) := by
        rw [hEq]
        funext q
        change -a q = (-1 : ℝ) * a q
        ring
      rw [hna,poisson_smul_first]
      change -((-1 : ℝ) * poissonBracket w (poissonBracket w x z) y p) = _
      ring
    rw [h',poisson_swap w z (poissonBracket w x y) p] at h
    linarith

instance ch26PoissonLieAlgebra (w : SymplecticForm E M) :
    LieAlgebra ℝ (Ch26PoissonFunctions w) where
  toModule := ch26PoissonModule w
  lie_smul := by
    intro r f g
    apply ContMDiffMap.ext
    intro p
    change poissonBracket w f.toSmooth (r • g.toSmooth : A) p =
      r * poissonBracket w f.toSmooth g.toSmooth p
    rw [poisson_swap w f.toSmooth (r • g.toSmooth : A) p,poisson_smul_first,
      poisson_swap w f.toSmooth g.toSmooth p]
    ring

/-- The bracket in the bundled Lie algebra is literally the book's
Poisson expression, with no replacement operation. -/
theorem ch26PoissonLie_bracket_apply (w : SymplecticForm E M)
    (f g : Ch26PoissonFunctions w) (p : M) :
    (⁅f,g⁆ : Ch26PoissonFunctions w).toSmooth p =
      poissonBracket w f.toSmooth g.toSmooth p := rfl

#print axioms ch26PoissonLieRing
#print axioms ch26PoissonLieAlgebra
#print axioms ch26PoissonLie_bracket_apply
end CannasHarness.Smooth.Ch26HamiltonianExact
