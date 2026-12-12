import CannasHarness.Chapter13ActualHomework9PsiInverse

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6400000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The target complement and restricted inner product determine J first on L₀ by
the actual pairing, then on JL₀ by its square, and therefore on all of V. -/
theorem bookHomework9PsiInverse_unique
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (L : BookTransverseLagrangians Ω L₀) (G : BookPositiveMetrics L₀)
    (J : BookCompatibleStructures Ω)
    (hL : Submodule.map J.1 L₀=L.1) (hG : bookCompatibleMetricOn J L₀=G) :
    J=bookHomework9PsiInverse Ω alt L₀ hL₀ L G := by
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  let Q := bookHomework9PsiInverse Ω alt L₀ hL₀ L G
  have hOn (x : L₀) : J.1 x=(K x : V) := by
    have hJx : J.1 x∈L.1 := hL ▸ Submodule.mem_map_of_mem x.property
    let y : L.1 := ⟨J.1 x,hJx⟩
    have hy : y=K x := by
      apply (bookLagrangianCrossPairingEquiv Ω L₀ L.1 hL₀ L.2.1 L.2.2.disjoint).injective
      apply LinearMap.ext
      intro a
      change Ω a (J.1 x)=Ω a (K x)
      exact (congrArg (fun F : BookPositiveMetrics L₀ => F.1 a x) hG).trans
        (bookLagrangianMetricBridge_pair Ω L₀ hL₀ L G a x).symm
    exact congrArg (Subtype.val : L.1→V) hy
  have hQ (x : L₀) : Q.1 x=(K x : V) := bookHomework9PsiInverse_apply_L₀ Ω alt L₀ hL₀ L G x
  have hA (x : L₀) : J.1 x=Q.1 x := (hOn x).trans (hQ x).symm
  have hB (y : L.1) : J.1 y=Q.1 y := by
    obtain ⟨x,hx⟩ := K.surjective y
    have j : J.1 x=(y : V) := (hOn x).trans (congrArg Subtype.val hx)
    have q : Q.1 x=(y : V) := (hQ x).trans (congrArg Subtype.val hx)
    calc
      J.1 y=J.1 (J.1 x) := congrArg J.1 j.symm
      _ = -((x : L₀) : V) := bookCompatible_sq J x
      _ = Q.1 (Q.1 x) := (bookCompatible_sq Q x).symm
      _ = Q.1 y := congrArg Q.1 q
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (bookPsiSplit L).surjective z
  change J.1 ((x : V)+(y : V))=Q.1 ((x : V)+(y : V))
  rw [map_add,map_add,hA,hB]

/-- Original Homework 9.1–2: the actual Psi is a bijection onto the actual
complementary lagrangian space times the positive symmetric metrics on L₀. -/
def bookHomework9PsiEquiv (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀) :
    BookCompatibleStructures Ω ≃ (BookTransverseLagrangians Ω L₀ × BookPositiveMetrics L₀) where
  toFun := bookHomework9Psi Ω alt L₀ hL₀
  invFun p := bookHomework9PsiInverse Ω alt L₀ hL₀ p.1 p.2
  left_inv J := (bookHomework9PsiInverse_unique Ω alt L₀ hL₀ _ _ J rfl rfl).symm
  right_inv p := Prod.ext
    (Subtype.ext (bookHomework9PsiInverse_image Ω alt L₀ hL₀ p.1 p.2))
    (bookHomework9PsiInverse_metricOn Ω alt L₀ hL₀ p.1 p.2)

theorem bookHomework9PsiEquiv_image (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀) (J : BookCompatibleStructures Ω) :
    (bookHomework9PsiEquiv Ω alt L₀ hL₀ J).1.1=Submodule.map J.1 L₀ := rfl

theorem bookHomework9PsiEquiv_metric (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀) (J : BookCompatibleStructures Ω) (a b : L₀) :
    (bookHomework9PsiEquiv Ω alt L₀ hL₀ J).2.1 a b=Ω a (J.1 b) := rfl

#print axioms bookHomework9PsiInverse_unique
#print axioms bookHomework9PsiEquiv
end CannasHarness.Smooth.HW09ActualPsi
