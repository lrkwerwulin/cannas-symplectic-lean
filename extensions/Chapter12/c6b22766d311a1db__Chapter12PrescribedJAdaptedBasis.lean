import CannasHarness.CodexAIGCChapter12SymplecticBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cannas Homework8.3(b): adapted basis for the prescribed compatible J

Print73/PDF81:b001, and §12.2 Remark3 print70/PDF78:b001. Unlike the
already proved reverse direction or Proposition12.3 existence of some J,
this constructs a symplectic basis adapted to the ORIGINAL GIVEN J.
No norm, basis, Lagrangian, or J-adapted frame is supplied as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped BigOperators
namespace CannasHarness.Book.Ch12PrescribedJAdaptedBasis
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A compatible positive pairing equips any actual subspace with its
own genuine inner product; no background norm on the original V is used. -/
@[reducible] def subspaceInnerCore (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V)
    (hJ : IsCompatibleComplexStructure Ω J) (L : Submodule ℝ V) :
    InnerProductSpace.Core ℝ L where
  inner u v := Ω (u : V) (J (v : V))
  conj_inner_symm u v := by exact (hJ.2.1 u v).symm
  re_inner_nonneg u := by
    change 0 ≤ Ω (u : V) (J (u : V))
    by_cases hu : (u : V) = 0
    · rw [hu,map_zero]
      exact le_rfl
    · exact (hJ.2.2 u hu).le
  add_left u v w := by
    change Ω ((u : V)+(v : V)) (J (w : V)) = _
    rw [map_add]
    rfl
  smul_left u v r := by
    change Ω (r • (u : V)) (J (v : V)) = r * Ω (u : V) (J (v : V))
    rw [map_smul]
    rfl
  definite u hu := by
    apply Subtype.ext
    by_contra hn
    exact (hJ.2.2 (u : V) hn).ne' hu

/-- The missing prescribed-J direction of Homework8.3(b). The returned
basis is on the original real carrier and adapted to the given original J. -/
theorem compatible_has_adaptedBasis (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (hnd : Ω.Nondegenerate) (J : V →ₗ[ℝ] V) (hJ : IsCompatibleComplexStructure Ω J) :
    ch12HasJAdaptedSymplecticBasis Ω J := by
  classical
  have hsk (u v : V) : Ω u v = -Ω v u := by
    have h := hΩ (u+v)
    simp only [map_add,LinearMap.add_apply,hΩ u,hΩ v,zero_add,add_zero] at h
    linarith
  obtain ⟨k,m,b,hrad,hee,_,_⟩ := CannasHarness.standard_form Ω hsk
  have hk : k = 0 := by
    by_contra hn
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact b.ne_zero _ (hnd.1 _ (hrad i))
  subst k
  let eIndex : (Fin 0 ⊕ (Fin m ⊕ Fin m)) ≃ (Fin m ⊕ Fin m) := Equiv.emptySum _ _
  have hIndex (i : Fin m ⊕ Fin m) : eIndex.symm i = .inr i := rfl
  let b₀ := b.reindex eIndex
  have hE (i j : Fin m) : Ω (b₀ (.inl i)) (b₀ (.inl j)) = 0 := by
    simpa only [b₀,Module.Basis.reindex_apply,hIndex] using hee i j
  have hDimV : Module.finrank ℝ V = 2*m := by
    simpa [Fintype.card_sum,two_mul] using Module.finrank_eq_card_basis b₀
  let e₀ : Fin m → V := fun i => b₀ (.inl i)
  let L := Submodule.span ℝ (range e₀)
  have hLI : LinearIndependent ℝ e₀ := b₀.linearIndependent.comp Sum.inl Sum.inl_injective
  let bL : Module.Basis (Fin m) ℝ L := Module.Basis.span hLI
  have hDimL : Module.finrank ℝ L = m := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis bL
  have hIso : ∀ u v : L, Ω (u : V) (v : V) = 0 := by
    have h : CannasHarness.Linear.IsIsotropic Ω L :=
      CannasHarness.Linear.isIsotropic_span_iff.mpr (by
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact hE i j)
    intro u v
    exact h u.property v v.property
  let c := subspaceInnerCore Ω J hJ L
  letI : InnerProductSpace.Core ℝ L := c
  letI : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := L)
  letI : InnerProductSpace ℝ L := InnerProductSpace.ofCore c.toCore
  let e : OrthonormalBasis (Fin m) ℝ L :=
    (stdOrthonormalBasis ℝ L).reindex (finCongr hDimL)
  have hInner (u v : L) : inner ℝ u v = Ω (u : V) (J (v : V)) := rfl
  let T : (L × L) →ₗ[ℝ] V :=
    L.subtype.comp (LinearMap.fst ℝ L L) +
      (J.comp L.subtype).comp (LinearMap.snd ℝ L L)
  have hT (u : L × L) : T u = (u.1 : V) + J (u.2 : V) := rfl
  have hTinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro u hu
    have heq : (u.1 : V) + J (u.2 : V) = 0 := hu
    have hPair : Ω (u.2 : V) (J (u.2 : V)) = 0 := by
      have h := congrArg (fun w : V => Ω (u.2 : V) w) heq
      rw [map_add,hIso,map_zero,zero_add] at h
      exact h
    have h₂ : u.2 = 0 := by
      apply Subtype.ext
      by_contra hn
      exact (hJ.2.2 (u.2 : V) hn).ne' hPair
    have h₁ : u.1 = 0 := by
      apply Subtype.ext
      simpa only [h₂,Submodule.coe_zero,map_zero,add_zero] using heq
    exact Prod.ext h₁ h₂
  have hDim : Module.finrank ℝ (L × L) = Module.finrank ℝ V := by
    rw [Module.finrank_prod,hDimL,hDimV]
    omega
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hTinj
  let q : (L × L) ≃ₗ[ℝ] V := LinearEquiv.ofBijective T ⟨hTinj,hTsurj⟩
  let B : Module.Basis (Fin m ⊕ Fin m) ℝ V := (e.toBasis.prod e.toBasis).map q
  have hBe (i : Fin m) : B (.inl i) = (e i : V) := by
    rw [Module.Basis.map_apply]
    change ((e.toBasis.prod e.toBasis (.inl i)).1 : V) +
      J ((e.toBasis.prod e.toBasis (.inl i)).2 : V) = (e i : V)
    rw [Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd]
    simp
  have hBf (i : Fin m) : B (.inr i) = J (e i : V) := by
    rw [Module.Basis.map_apply]
    change ((e.toBasis.prod e.toBasis (.inr i)).1 : V) +
      J ((e.toBasis.prod e.toBasis (.inr i)).2 : V) = J (e i : V)
    rw [Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd]
    simp
  have hPres : ∀ u v : V, Ω (J u) (J v) = Ω u v :=
    ((ch12_compatible_iff_preserves_and_tames Ω hΩ J hJ.1).mp hJ).1
  refine ⟨m,B,?_,?_,?_,?_⟩
  · intro i
    rw [hBf,hBe]
  · intro i j
    rw [hBe,hBe]
    exact hIso _ _
  · intro i j
    rw [hBf,hBf,hPres]
    exact hIso _ _
  · intro i j
    rw [hBe,hBf,← hInner]
    exact e.inner_eq_ite i j

/-- Exact original Homework8.3(b) equivalence: the forward implication
constructs the adapted basis, and the unchanged prior reverse proof is reused. -/
theorem adaptedBasisCriterion (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) :
    ch12_adaptedBasisCriterionStatement Ω J := by
  intro hΩ hnd hJ
  exact ⟨compatible_has_adaptedBasis Ω hΩ hnd J,ch12_compatible_of_adaptedBasis Ω hΩ J hJ⟩

#print axioms compatible_has_adaptedBasis
#print axioms adaptedBasisCriterion
end CannasHarness.Book.Ch12PrescribedJAdaptedBasis
