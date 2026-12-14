import CannasHarness.Chapter26ActualPerfectBracketOrbitDescent
import CannasHarness.Chapter26ActualOrbitNativeCocycle
import CannasHarness.Chapter26ActualAllGroupAdjointBracket
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual first and second Chevalley–Eilenberg vanishing assumptions
with trivial real coefficients, and the unique original normalized
smooth moment map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TG" => GroupLieAlgebra ID G
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Bilin" => (D →L[ℝ] D →L[ℝ] ℝ)
local notation "IV" => 𝓘(ℝ,Dual)

omit [FiniteDimensional ℝ D] [LieGroup ID ∞ G] in
def ch26_nativeBracket (X Y : D) : D := (⁅(show TG from X),(show TG from Y)⁆ : TG)

variable (D G) in
/-- In degree one there are no nonzero coboundaries for the trivial action;
the displayed bracket annihilation is the algebraic cocycle equation. -/
def ch26ActualH1Zero : Prop :=
  ∀ β : Module.Dual ℝ D, (∀ X Y, β (ch26_nativeBracket (D := D) (G := G) X Y) = 0) → β = 0

variable (D G) in
/-- The genuine alternating 2-cocycles with the trivial real action are
precisely the displayed cycle condition; the CE coboundary is -β([X,Y]). -/
def ch26ActualH2Zero : Prop :=
  ∀ c : LinearMap.BilinForm ℝ D, c.IsAlt →
    (∀ X Y Z, c (ch26_nativeBracket (D := D) (G := G) X Y) Z +
        c (ch26_nativeBracket (D := D) (G := G) Y Z) X +
        c (ch26_nativeBracket (D := D) (G := G) Z X) Y = 0) →
    ∃ β : Module.Dual ℝ D, ∀ X Y, c X Y = -β (ch26_nativeBracket (D := D) (G := G) X Y)

omit [FiniteDimensional ℝ D] [LieGroup ID ∞ G] in
theorem ch26_actual_H1_perfect (h₁ : ch26ActualH1Zero D G) :
    Submodule.span ℝ (range (fun xy : D × D => ch26_nativeBracket (D := D) (G := G) xy.1 xy.2)) = ⊤ := by
  let S := Submodule.span ℝ (range (fun xy : D × D => ch26_nativeBracket (D := D) (G := G) xy.1 xy.2))
  change S = ⊤
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  exact h₁ f (fun X Y => (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨(X,Y),rfl⟩))

private def algebraicBilinear (C : Bilin) : LinearMap.BilinForm ℝ D :=
  LinearMap.mk₂ ℝ (fun u v => C u v)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)

private theorem ch26_original_orbit_pointwise_exact
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (h₂ : ch26ActualH2Zero D G) (p : M) :
    ∃ μ : Dual, ∀ X Y : D, ch26ActualOrbitBilinear ψ w p X Y = μ (ch26_nativeBracket (D := D) (G := G) X Y) := by
  let K := ch26ActualOrbitBilinear ψ w p
  let c := algebraicBilinear K
  have hCK (X Y : D) : c X Y = ch26OrbitCoefficient ψ w p X Y :=
    ch26_actual_orbit_bilinear_eval ψ w p X Y
  have hAlt : c.IsAlt := by
    intro X
    rw [hCK]
    unfold ch26OrbitCoefficient Form.eval₂
    exact (w.form p).map_eq_zero_of_eq _ (by rfl) Fin.zero_ne_one
  have hCycle (X Y Z : D) : c (ch26_nativeBracket (D := D) (G := G) X Y) Z +
       c (ch26_nativeBracket (D := D) (G := G) Y Z) X + c (ch26_nativeBracket (D := D) (G := G) Z X) Y = 0 := by
    let u : TG := X
    let v : TG := Y
    let z : TG := Z
    letI : LieGroup ID (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
    have h := ch26_original_orbit_signed_cocycle ψ w hψ p u v z
    change -ch26OrbitCoefficient ψ w p (ch26_nativeBracket (D := D) (G := G) X Y) Z +
        ch26OrbitCoefficient ψ w p (ch26_nativeBracket (D := D) (G := G) X Z) Y -
        ch26OrbitCoefficient ψ w p (ch26_nativeBracket (D := D) (G := G) Y Z) X = 0 at h
    have he : ch26_nativeBracket (D := D) (G := G) Z X = -ch26_nativeBracket (D := D) (G := G) X Z := by
      change ⁅z,u⁆ = -⁅u,z⁆
      exact (lie_skew z u).symm
    rw [hCK,hCK,he,hCK]
    have hneg : ch26OrbitCoefficient ψ w p (-ch26_nativeBracket (D := D) (G := G) X Z) Y =
        -ch26OrbitCoefficient ψ w p (ch26_nativeBracket (D := D) (G := G) X Z) Y := by
      rw [←ch26_actual_orbit_bilinear_eval,←ch26_actual_orbit_bilinear_eval,map_neg,neg_apply]
    rw [hneg]
    linarith
  obtain ⟨β,hβ⟩ := h₂ c hAlt hCycle
  let L : Dual := β.toContinuousLinearMap
  refine ⟨-L,?_⟩
  intro X Y
  exact hβ X Y

private theorem ch26_moment_along_all_tangents
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (h₁ : ch26ActualH1Zero D G) (μ : M → Dual)
    (hμ : ContMDiff IE IV ∞ μ)
    (hB : ∀ (p : M) (X Y : D), μ p (ch26_nativeBracket (D := D) (G := G) X Y) =
      ch26ActualOrbitBilinear ψ w p X Y)
    (p : M) (X : TG) (v : TangentSpace IE p) :
    mfderiv IE IR (fun q => μ q X) p v = Form.eval₂ w.form p (ψ.fundamental X p) v := by
  let L : Dual := mfderiv IE IV μ p v
  let K : D →L[ℝ] E := mfderiv ID IE (fun g : G => ψ.action g p) 1
  let R : Dual := ((ch26AltTwoBilinear (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p)).flip v).comp K
  have hL (u : D) : mfderiv IE IR (fun q => μ q u) p v = L u := by
    let ev : Dual →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
    have hev : ContMDiff IV IR ∞ ev := ev.contMDiff
    have h := mfderiv_comp (I' := IV) p
      (hev.mdifferentiableAt (x := μ p) (by simp)) (hμ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,ev.fderiv] at h
    exact DFunLike.congr_fun h v
  have hR (u : D) : R u = Form.eval₂ w.form p (ψ.fundamental u p) v := by
    change ch26AltTwoBilinear (F := E) (w.form p) (K u) v = _
    rw [ch26AltTwoBilinear_eval]
    rfl
  have e : L = R := ch26_dual_extensional_on_perfect_bracket (ch26_actual_H1_perfect h₁)
    (fun a b => by
      rw [←hL,hR]
      have h := funext (fun q => (hB q a b).trans (ch26_actual_orbit_bilinear_eval ψ w q a b))
      change mfderiv IE IR (fun q => μ q (ch26_nativeBracket (D := D) (G := G) a b)) p v = _
      rw [h]
      exact ch26_original_orbit_bracket_differential ψ w hψ p a b v)
  exact (hL X).trans ((DFunLike.congr_fun e X).trans (hR X))

private theorem ch26_moment_equivariant_all_components
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (h₁ : ch26ActualH1Zero D G) (μ : M → Dual)
    (hB : ∀ (p : M) (X Y : D), μ p (ch26_nativeBracket (D := D) (G := G) X Y) =
      ch26ActualOrbitBilinear ψ w p X Y)
    (g : G) (p : M) (X : TG) :
    μ (ψ.action g p) X = μ p (adjointAtOne (D := D) g⁻¹ X) := by
  have hcomp (a : G) (q : M) : (μ (ψ.action a q)).comp (ch26AdjointLinear (D := D) a) = μ q := by
    apply ch26_dual_extensional_on_perfect_bracket (ch26_actual_H1_perfect h₁)
    intro u v
    change μ (ψ.action a q) ((ch26AdjointLinear (D := D) a) ⁅(show TG from u),(show TG from v)⁆) =
      μ q (ch26_nativeBracket (D := D) (G := G) u v)
    rw [ch26_actual_adjoint_preserves_bracket]
    change μ (ψ.action a q) (ch26_nativeBracket (D := D) (G := G) (ch26AdjointLinear (D := D) a u)
      (ch26AdjointLinear (D := D) a v)) = _
    rw [hB,hB,ch26_actual_orbit_bilinear_eval,ch26_actual_orbit_bilinear_eval,
      ch26_adjointLinear_apply,ch26_adjointLinear_apply]
    exact ch26_genuine_orbit_adjoint_invariant ψ w hψ a q u v
  have h := DFunLike.congr_fun (hcomp g⁻¹ (ψ.action g p)) X
  change μ (ψ.action g⁻¹ (ψ.action g p)) (adjointAtOne (D := D) g⁻¹ X) = μ (ψ.action g p) X at h
  rw [←ψ.mul,inv_mul_cancel,ψ.one] at h
  exact h.symm

/-- Original Theorem 26.2. The only input concerning the action is its
literal symplectic condition; no connectedness or compactness conditions
are imposed, and no comoment lift or action derivative is supplied. -/
theorem ch26_original_theorem26_2_arbitrary_lie_group
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (h₁ : ch26ActualH1Zero D G) (h₂ : ch26ActualH2Zero D G) :
    ψ.IsHamiltonian w := by
  obtain ⟨μ,hμ,hμB⟩ := ch26_smooth_orbit_descent_of_pointwise_exactness
    (ch26_actual_H1_perfect h₁) (ch26ActualOrbitBilinear ψ w)
    (ch26_actual_orbit_bilinear_smooth ψ w) (ch26_original_orbit_pointwise_exact ψ w hψ h₂)
  exact ⟨hψ,μ,⟨hμ,fun X p v => ch26_moment_along_all_tangents ψ w hψ h₁ μ hμ hμB p X v,
    ch26_moment_equivariant_all_components ψ w hψ h₁ μ hμB⟩⟩

#print axioms ch26_actual_H1_perfect
#print axioms ch26_original_theorem26_2_arbitrary_lie_group
end CannasHarness.Smooth.Ch26OrbitDescent
