import CannasHarness.NativeEquivariantSkew
import CannasHarness.NativePositiveSpectralRoot

noncomputable section
open scoped InnerProductSpace Manifold ContDiff
namespace CannasHarness.NativeDelzant

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Put the inner-product topology furnished by B on the algebraic space only
inside the spectral argument. The returned maps are algebraic and make
no assertion that an ambient norm equals the B norm. -/
theorem positiveBilinear_spectralRoot (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hBs : ∀ u v, B u v = B v u) (hBp : ∀ u ≠ 0, 0 < B u u)
    (T : V →ₗ[ℝ] V) (hTs : ∀ u v, B (T u) v = B u (T v))
    (hTp : ∀ v ≠ 0, 0 < B (T v) v) :
    ∃ S : V ≃ₗ[ℝ] V, (∀ v, S (S v) = T v) ∧
      (∀ u v, B (S u) v = B u (S v)) ∧ (∀ v ≠ 0, 0 < B (S v) v) ∧
      ∀ (L : V →ₗ[ℝ] V), (∀ v, T (L v) = L (T v)) → ∀ v, S (L v) = L (S v) := by
  classical
  letI core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => B u v
      conj_inner_symm := fun x y => hBs y x
      re_inner_nonneg := by
        intro x
        change 0 ≤ B x x
        by_cases hx : x = 0
        · simp [hx]
        · exact le_of_lt (hBp x hx)
      add_left := by simp
      smul_left := by simp
      definite := by
        intro x hx
        by_contra hh
        exact (ne_of_gt (hBp x hh)) hx }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  exact positiveSymmetric_spectralRoot T hTs hTp

variable {G : Type*}

/-- Polar normalization of A. The exact Ω(u,Kv) metric is symmetric positive,
K preserves Ω, K²=-Id, and K commutes with every displayed linear action. -/
theorem skewPolar_compatibleComplex
    (ρ : G → V →ₗ[ℝ] V) (B Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A : V ≃ₗ[ℝ] V)
    (hBs : ∀ u v, B u v = B v u) (hBp : ∀ u ≠ 0, 0 < B u u)
    (hA : ∀ u v, B (A u) v = Ω u v) (hAs : ∀ u v, B (A u) v = -B u (A v))
    (hAc : ∀ g u, A (ρ g u) = ρ g (A u))
    (hT : ∀ u v, B (-(A (A u))) v = B u (-(A (A v))))
    (hTp : ∀ v ≠ 0, 0 < B (-(A (A v))) v) :
    ∃ K : V →ₗ[ℝ] V,
      (∀ u, K (K u) = -u) ∧ (∀ g u, K (ρ g u) = ρ g (K u)) ∧
      (∀ u v, Ω u (K v) = Ω v (K u)) ∧ (∀ u ≠ 0, 0 < Ω u (K u)) ∧
      ∀ u v, Ω (K u) (K v) = Ω u v := by
  let T := -(A.toLinearMap.comp A.toLinearMap)
  obtain ⟨S, hSq, hSs, hSp, hComm⟩ := positiveBilinear_spectralRoot B hBs hBp T hT hTp
  have hSA (u : V) : S (A u) = A (S u) :=
    hComm A.toLinearMap (fun v => by change -(A (A (A v))) = A (-(A (A v))); rw [map_neg]) u
  have hSρ (g : G) (u : V) : S (ρ g u) = ρ g (S u) := by
    apply hComm
    intro v
    change -(A (A (ρ g v))) = ρ g (-(A (A v)))
    rw [hAc, hAc, map_neg]
  have hInvA (u : V) : S.symm (A u) = A (S.symm u) := by
    apply S.injective
    rw [S.apply_symm_apply, hSA, S.apply_symm_apply]
  have hInvρ (g : G) (u : V) : S.symm (ρ g u) = ρ g (S.symm u) := by
    apply S.injective
    rw [S.apply_symm_apply, hSρ, S.apply_symm_apply]
  let K : V →ₗ[ℝ] V := S.symm.toLinearMap.comp A.toLinearMap
  have hK (u : V) : K u = S.symm (A u) := rfl
  have hKsq (u : V) : K (K u) = -u := by
    rw [hK, hK, ← hInvA]
    apply S.injective
    rw [S.apply_symm_apply]
    apply S.injective
    rw [S.apply_symm_apply, hSq]
    change A (A u) = -(A (A (-u)))
    rw [map_neg, map_neg, neg_neg]
  have hKcomm (g : G) (u : V) : K (ρ g u) = ρ g (K u) := by
    rw [hK, hAc, hInvρ, hK]
  have hSk (u : V) : S (K u) = A u := by rw [hK, S.apply_symm_apply]
  have hmetric (u v : V) : Ω u (K v) = B (S (K u)) (K v) := by
    rw [hSk, hA]
  have hsym (u v : V) : Ω u (K v) = Ω v (K u) := by
    rw [hmetric, hmetric, hSs, hBs (K u) (S (K v))]
  have hpos (u : V) (hu : u ≠ 0) : 0 < Ω u (K u) := by
    rw [hmetric]
    apply hSp
    intro hz
    have haz : A u = 0 := by rw [← hSk, hz, map_zero]
    exact hu (A.injective (haz.trans A.map_zero.symm))
  have hskew (u v : V) : Ω u v = -Ω v u := by
    rw [← hA, ← hA, hAs, hBs u (A v)]
  refine ⟨K, hKsq, hKcomm, hsym, hpos, ?_⟩
  intro u v
  rw [hsym (K u) v, hKsq, LinearMap.map_neg, hskew v u, neg_neg]
end Algebra

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H}
    [IsManifold (𝓘(ℝ, E)) ∞ M] [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- A compatible complex structure on the actual fixed-point tangent space,
equivariant for the actual derivative of the original torus action. -/
theorem torusFixedPointRepresentation_compatibleComplex
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (w : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) w.form = w.form) :
    let ρ := torusFixedPointRepresentation x hx h
    let Ω (u v : E) := Smooth.Form.eval₂ w.form x u v
    ∃ K : E →ₗ[ℝ] E,
      (∀ u, K (K u) = -u) ∧ (∀ g u, K (ρ g u) = ρ g (K u)) ∧
      (∀ u v, Ω u (K v) = Ω v (K u)) ∧ (∀ u ≠ 0, 0 < Ω u (K u)) ∧
      ∀ u v, Ω (K u) (K v) = Ω u v := by
  let ρ := torusFixedPointRepresentation x hx h
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form x
  let Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := nativeTwoFormLower W
  have hΩ (u v : E) : Ω u v = Smooth.Form.eval₂ w.form x u v :=
    nativeTwoFormLower_apply W u v
  obtain ⟨B, A, hBs, hBp, _, hA, hAs, hAc, hT, hTp⟩ :=
    torusFixedPointRepresentation_equivariant_skew x hx h w hw
  obtain ⟨K, hKs, hKc, hKm, hKp, hKω⟩ := skewPolar_compatibleComplex
    (fun g => (ρ g).toLinearMap) B Ω A hBs hBp
    (fun u v => (hA u v).trans (hΩ u v).symm) hAs hAc hT hTp
  exact ⟨K, hKs, hKc, fun u v => (hΩ u (K v)).symm.trans ((hKm u v).trans (hΩ v (K u))),
    fun u hu => lt_of_lt_of_eq (hKp u hu) (hΩ u (K u)),
    fun u v => (hΩ (K u) (K v)).symm.trans ((hKω u v).trans (hΩ u v))⟩
end Native
end CannasHarness.NativeDelzant
