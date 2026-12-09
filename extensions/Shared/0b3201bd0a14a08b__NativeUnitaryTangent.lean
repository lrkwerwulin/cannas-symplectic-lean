import CannasHarness.NativeCompatibleComplex
import Mathlib.LinearAlgebra.Complex.Module

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
namespace CannasHarness.NativeDelzant

section ComplexStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def complexScalarLift (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u) :
    ℂ →ₐ[ℝ] Module.End ℝ V :=
  Complex.liftAux K (by ext u; exact hK u)

@[implicit_reducible]
def polarComplexModule (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u) : Module ℂ V :=
  Module.compHom V (complexScalarLift K hK).toRingHom

theorem polarComplex_smul (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (z : ℂ) (u : V) :
    letI : Module ℂ V := polarComplexModule K hK
    z • u = z.re • u + z.im • K u := by
  change complexScalarLift K hK z u = _
  rw [complexScalarLift, Complex.liftAux_apply]
  rfl

theorem polarComplex_ofReal_smul (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (a : ℝ) (u : V) :
    letI : Module ℂ V := polarComplexModule K hK
    (a : ℂ) • u = a • u := by
  rw [polarComplex_smul]
  simp

theorem polarComplex_I_smul (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u) (u : V) :
    letI : Module ℂ V := polarComplexModule K hK
    Complex.I • u = K u := by
  rw [polarComplex_smul]
  simp

theorem polarComplex_scalarTower (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u) :
    letI : Module ℂ V := polarComplexModule K hK
    IsScalarTower ℝ ℂ V := by
  letI : Module ℂ V := polarComplexModule K hK
  constructor
  intro a z u
  rw [← polarComplex_ofReal_smul K hK a (z • u), ← mul_smul]
  congr 1

theorem polarComplex_finite [FiniteDimensional ℝ V]
    (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u) :
    letI : Module ℂ V := polarComplexModule K hK
    FiniteDimensional ℂ V := by
  letI : Module ℂ V := polarComplexModule K hK
  letI : IsScalarTower ℝ ℂ V := polarComplex_scalarTower K hK
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ V

/-- A real endomorphism commuting with K is complex-linear for exactly the
new multiplication. No extension of the vector space is involved. -/
def polarLiftEnd (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (T : V →ₗ[ℝ] V) (hT : ∀ u, K (T u) = T (K u)) :
    letI : Module ℂ V := polarComplexModule K hK
    V →ₗ[ℂ] V := by
  letI : Module ℂ V := polarComplexModule K hK
  exact { toFun := T
          map_add' := T.map_add
          map_smul' := by
            intro z u
            simp only [RingHom.id_apply, polarComplex_smul K hK, map_add, map_smul, hT] }

def polarLiftRepresentation {G : Type*} [Monoid G]
    (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (ρ : G →* (V →ₗ[ℝ] V)) (hρ : ∀ t u, K (ρ t u) = ρ t (K u)) :
    letI : Module ℂ V := polarComplexModule K hK
    G →* (V →ₗ[ℂ] V) := by
  letI : Module ℂ V := polarComplexModule K hK
  exact { toFun := fun g => polarLiftEnd K hK (ρ g) (hρ g)
          map_one' := by ext u; change ρ 1 u = u; rw [map_one]; rfl
          map_mul' := by intro a b; ext u; change ρ (a*b) u = ρ a (ρ b u); rw [map_mul]; rfl }

theorem polarLiftRepresentation_apply {G : Type*} [Monoid G]
    (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (ρ : G →* (V →ₗ[ℝ] V)) (hρ : ∀ t u, K (ρ t u) = ρ t (K u)) (t : G) (u : V) :
    letI : Module ℂ V := polarComplexModule K hK
    polarLiftRepresentation K hK ρ hρ t u = ρ t u := rfl

/-- For Mathlib's conjugate-linear-first convention the imaginary part is
+Ω. Its real part is the positive form Ω(u,Kv). -/
@[implicit_reducible]
def polarHermitianCore (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ u v, Ω u v = -Ω v u)
    (hg : ∀ u v, Ω u (K v) = Ω v (K u))
    (hp : ∀ u ≠ 0, 0 < Ω u (K u))
    (hkω : ∀ u v, Ω (K u) (K v) = Ω u v) :
    letI : Module ℂ V := polarComplexModule K hK
    InnerProductSpace.Core ℂ V := by
  letI : Module ℂ V := polarComplexModule K hK
  have hk (u v : V) : Ω (K u) v = -Ω u (K v) := by
    have h := hkω u (K v)
    rw [hK, map_neg] at h
    exact (neg_eq_iff_eq_neg.mp h)
  exact
    { inner := fun u v => ⟨Ω u (K v), Ω u v⟩
      conj_inner_symm := by
        intro u v
        apply Complex.ext
        · exact hg v u
        · exact (ha u v).symm
      re_inner_nonneg := by
        intro u
        change 0 ≤ Ω u (K u)
        by_cases h : u = 0
        · simp [h]
        · exact le_of_lt (hp u h)
      add_left := by
        intro u v q
        apply Complex.ext <;> simp [map_add]
      smul_left := by
        intro u v z
        rw [polarComplex_smul K hK]
        apply Complex.ext
        · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im, hkω]
          ring
        · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im, hk]
          ring
      definite := by
        intro u h
        by_contra hn
        exact (ne_of_gt (hp u hn)) (congrArg Complex.re h) }

theorem polarHermitianCore_inner_apply (K : V →ₗ[ℝ] V) (hK : ∀ u, K (K u) = -u)
    (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ u v, Ω u v = -Ω v u) (hg : ∀ u v, Ω u (K v) = Ω v (K u))
    (hp : ∀ u ≠ 0, 0 < Ω u (K u)) (hkω : ∀ u v, Ω (K u) (K v) = Ω u v)
    (u v : V) :
    letI : Module ℂ V := polarComplexModule K hK
    (polarHermitianCore K hK Ω ha hg hp hkω).inner u v = ⟨Ω u (K v), Ω u v⟩ := rfl
end ComplexStructure

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- Construct the complex-linear representation and Hermitian core for the
actual torus fixed-point derivative. Preserves the original form and scalar
action on real scalars. Continuity in an induced norm is separate. -/
theorem torusFixedPointRepresentation_unitaryCore
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ (Q : InnerProductSpace.Core ℂ E)
        (R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E)),
        (∀ u v, Q.inner u v = ⟨Smooth.Form.eval₂ w.form x u (K v),
          Smooth.Form.eval₂ w.form x u v⟩) ∧
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        ∀ t u v, Q.inner (R t u) (R t v) = Q.inner u v := by
  let ρ₀ := torusFixedPointRepresentation x hx h
  let ρ : Multiplicative (UnitTorus n) →* (E →ₗ[ℝ] E) :=
    { toFun := fun g => (ρ₀ g).toLinearMap
      map_one' := by ext u; change ρ₀ 1 u = u; rw [map_one]; rfl
      map_mul' := by intro a b; ext u; change ρ₀ (a*b) u = ρ₀ a (ρ₀ b u); rw [map_mul]; rfl }
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form x
  let Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := nativeTwoFormLower W
  have read (u v : E) : Ω u v = Smooth.Form.eval₂ w.form x u v :=
    nativeTwoFormLower_apply W u v
  obtain ⟨K, hK, hcomm, hs, hp, hKω⟩ :=
    torusFixedPointRepresentation_compatibleComplex x hx h w hw
  have ha (u v : E) : Ω u v = -Ω v u := by
    have diag (y : E) : Ω y y = 0 := by
      rw [read]
      exact W.map_eq_zero_of_eq (![y,y]) (i := 0) (j := 1) rfl (by decide)
    have hv := diag (u + v)
    simp only [map_add, LinearMap.add_apply, diag, zero_add, add_zero] at hv
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hv)
  have hinv (t : Multiplicative (UnitTorus n)) (u v : E) :
      Ω (ρ t u) (ρ t v) = Ω u v := by
    have he := congrArg (fun s : E [⋀^Fin 2]→L[ℝ] ℝ => s ![u,v])
      (torusFixedPointRepresentation_preserves_form x hx h w.form hw t)
    have heq : (fun i : Fin 2 => ρ₀ t (![u,v] i)) = ![ρ₀ t u, ρ₀ t v] := by
      funext i
      fin_cases i <;> rfl
    change W (fun i : Fin 2 => ρ₀ t (![u,v] i)) = _ at he
    rw [heq] at he
    rw [read, read]
    change W ![ρ₀ t u, ρ₀ t v] = W ![u,v]
    exact he
  have hgs (u v : E) : Ω u (K v) = Ω v (K u) := by simpa only [read] using hs u v
  have hgp (u : E) (hu : u ≠ 0) : 0 < Ω u (K u) := by simpa only [read] using hp u hu
  have hκ (u v : E) : Ω (K u) (K v) = Ω u v := by simpa only [read] using hKω u v
  letI : Module ℂ E := polarComplexModule K hK
  let Q := polarHermitianCore K hK Ω ha hgs hgp hκ
  let R := polarLiftRepresentation K hK ρ hcomm
  refine ⟨K, hK, Q, R, ?_, ?_, ?_⟩
  · intro u v
    change Complex.mk (Ω u (K v)) (Ω u v) = _
    rw [read, read]
  · intro t u
    exact polarLiftRepresentation_apply K hK ρ hcomm t u
  · intro t u v
    change Complex.mk (Ω (ρ t u) (K (ρ t v))) (Ω (ρ t u) (ρ t v)) =
      Complex.mk (Ω u (K v)) (Ω u v)
    rw [show K (ρ t v) = ρ t (K v) from hcomm t v, hinv, hinv]
end Native

end CannasHarness.NativeDelzant
