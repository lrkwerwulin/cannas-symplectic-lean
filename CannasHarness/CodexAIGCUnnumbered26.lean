import CannasHarness.CodexAIGCConnections
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas, Chapter 26, printed p. 167: the unnumbered corollary of the
uniqueness proof, without the hypothesis that the commutator is all of
the Lie algebra.  The shift calculation uses the existing moment-map
predicate, adjoint action, and Lie bracket at the identity. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The annihilator of the commutator span in the continuous dual. -/
def ch26CommutatorAnnihilator : Submodule ℝ (D →L[ℝ] ℝ) where
  carrier := {c | ∀ X Y : D, c (lieBracketAtUnit (G := G) X Y) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb X Y
    simp [ha X Y, hb X Y]
  smul_mem' := by
    intro t c hc X Y
    simp [hc X Y]

/-- A covector fixed by the coadjoint transformations in Definition 22.1. -/
def ch26CoadjointFixed (c : D →L[ℝ] ℝ) : Prop :=
  ∀ (g : G) (X : D), c (adjointAtOne (D := D) g⁻¹ X) = c X

/-- Smoothness of each scalar component in the existing model. -/
theorem ch26MomentMap_componentSmooth
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ) (X : D) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q ↦ μ q X) :=
  (ContinuousLinearMap.apply ℝ ℝ X).contMDiff.comp hμ.smooth

/-- A constant coadjoint-fixed covector preserves the actual moment-map
equations, including equivariance. -/
theorem ch26MomentMap_add_fixed
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ)
    (c : D →L[ℝ] ℝ) (hc : ch26CoadjointFixed (G := G) c) :
    IsMomentMap ψ w (fun p ↦ μ p + c) where
  smooth := hμ.smooth.add contMDiff_const
  hamiltonian X p v := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      ((fun q : M ↦ μ q X) + (fun _ : M ↦ c X)) p v = _
    rw [mfderiv_add ((ch26MomentMap_componentSmooth hμ X).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mfderiv_const]
    let d : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q : M ↦ μ q X) p
    change (d + (0 : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ)) v = _
    exact (congrArg (fun A : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ ↦ A v)
      (add_zero d)).trans (hμ.hamiltonian X p v)
  equivariant g p X := by
    change μ (ψ.action g p) X + c X =
      μ p (adjointAtOne (D := D) g⁻¹ X) + c (adjointAtOne (D := D) g⁻¹ X)
    rw [hμ.equivariant, hc]

/-- The scalar components of the difference of two moment maps have zero
differential, before the connected-manifold argument is applied. -/
theorem ch26MomentMap_sub_mfderiv_eq_zero
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ ν : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap ψ w ν)
    (X : D) (p : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q : M ↦ (ν q - μ q) X) p = 0 := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun q : M ↦ ν q X) - (fun q : M ↦ μ q X)) p = 0
  rw [mfderiv_sub ((ch26MomentMap_componentSmooth hν X).mdifferentiableAt (by simp))
    ((ch26MomentMap_componentSmooth hμ X).mdifferentiableAt (by simp))]
  let dν : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q : M ↦ ν q X) p
  let dμ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q : M ↦ μ q X) p
  have h : dν = dμ := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hν.hamiltonian X p v).trans (hμ.hamiltonian X p v).symm
  change dν - dμ = 0
  rw [h, sub_self]

/-- The unnumbered corollary as stated, in the affine-torsor form:
after choosing one moment map, each moment map is a unique constant
translate by an annihilator covector, and all such translates work. -/
def ch26MomentMapsTorsorStatement [ConnectedSpace M] [ConnectedSpace G] [CompactSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : Prop :=
  ∀ μ : M → D →L[ℝ] ℝ, IsMomentMap ψ w μ →
  ∀ ν : M → D →L[ℝ] ℝ, IsMomentMap ψ w ν ↔
    ∃! c : ch26CommutatorAnnihilator (D := D) (G := G), ∀ p, ν p = μ p + c.val

/-- Reduction of the exact book statement to two independent geometric
facts: scalar constancy for zero differential and coadjoint invariance
versus commutator annihilation. The module does not postulate them. -/
theorem ch26MomentMapsTorsor_of_geometry
    [ConnectedSpace M] [ConnectedSpace G] [CompactSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hconst : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p = 0) → ∀ p q, f p = f q)
    (hfixed : ∀ c : D →L[ℝ] ℝ, ch26CoadjointFixed (G := G) c ↔
      c ∈ ch26CommutatorAnnihilator (D := D) (G := G)) :
    ch26MomentMapsTorsorStatement ψ w := by
  intro μ hμ ν
  let p₀ : M := Classical.choice inferInstance
  constructor
  · intro hν
    let c := ν p₀ - μ p₀
    have heq : ∀ p, ν p = μ p + c := by
      intro p
      have hp : ν p - μ p = c := by
        ext X
        exact hconst (fun q ↦ (ν q - μ q) X)
          ((ch26MomentMap_componentSmooth hν X).sub (ch26MomentMap_componentSmooth hμ X))
          (ch26MomentMap_sub_mfderiv_eq_zero hμ hν X) p p₀
      rw [← hp]
      abel
    have hc : ch26CoadjointFixed (G := G) c := by
      intro g X
      have hg := hν.equivariant g p₀ X
      rw [heq (ψ.action g p₀), heq p₀] at hg
      change μ (ψ.action g p₀) X + c X =
        μ p₀ (adjointAtOne (D := D) g⁻¹ X) + c (adjointAtOne (D := D) g⁻¹ X) at hg
      rw [hμ.equivariant] at hg
      exact (add_left_cancel hg).symm
    refine ⟨⟨c, (hfixed c).mp hc⟩, heq, ?_⟩
    intro b hb
    apply Subtype.ext
    exact add_left_cancel ((hb p₀).symm.trans (heq p₀))
  · rintro ⟨c,hc,_⟩
    have hfun : ν = fun p ↦ μ p + c.val := funext hc
    rw [hfun]
    exact ch26MomentMap_add_fixed hμ c.val ((hfixed c.val).mpr c.property)

end CannasHarness.Smooth
