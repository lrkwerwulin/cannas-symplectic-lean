import CannasHarness.Chapter13ActualHomework9PsiForward

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
def bookPsiSplit {Ω : LinearMap.BilinForm ℝ V} {L₀ : Submodule ℝ V}
    (L : BookTransverseLagrangians Ω L₀) : (L₀×L.1)≃ₗ[ℝ]V :=
  L₀.prodEquivOfIsCompl L.1 L.2.2

omit [FiniteDimensional ℝ V] in
theorem bookPsiSplit_apply {Ω : LinearMap.BilinForm ℝ V} {L₀ : Submodule ℝ V}
    (L : BookTransverseLagrangians Ω L₀) (p : L₀×L.1) :
    bookPsiSplit L p=(p.1 : V)+(p.2 : V) := rfl

/-- After finding K by the true pairing, form J(a,l)=(-K⁻¹l,Ka)
in the actual complementary subspaces. -/
def bookPsiReconstructedEnd (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) : Module.End ℝ V := by
  let E := bookPsiSplit L
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  let M : (L₀×L.1)→ₗ[ℝ](L₀×L.1) :=
    (((-K.symm.toLinearMap).comp (LinearMap.snd ℝ L₀ L.1)).prod
      (K.toLinearMap.comp (LinearMap.fst ℝ L₀ L.1)))
  exact E.toLinearMap.comp (M.comp E.symm.toLinearMap)

theorem bookPsiReconstructedEnd_apply_split
    (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) (p : L₀×L.1) :
    bookPsiReconstructedEnd Ω L₀ hL₀ L G (bookPsiSplit L p) =
      bookPsiSplit L (-(bookLagrangianMetricBridge Ω L₀ hL₀ L G).symm p.2,
        bookLagrangianMetricBridge Ω L₀ hL₀ L G p.1) := by
  let E := bookPsiSplit L
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  change E (-(K.symm (E.symm (E p)).2),K (E.symm (E p)).1)=E (-(K.symm p.2),K p.1)
  rw [E.symm_apply_apply]

theorem bookPsiReconstructedEnd_square
    (Ω : LinearMap.BilinForm ℝ V) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) :
    (bookPsiReconstructedEnd Ω L₀ hL₀ L G)^2=(-1 : Module.End ℝ V) := by
  let E := bookPsiSplit L
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  let J := bookPsiReconstructedEnd Ω L₀ hL₀ L G
  have hA (p : L₀×L.1) : J (E p)=E (-(K.symm p.2),K p.1) :=
    bookPsiReconstructedEnd_apply_split Ω L₀ hL₀ L G p
  apply LinearMap.ext
  intro x
  obtain ⟨p,rfl⟩ := E.surjective x
  change J (J (E p))= -(E p)
  rw [hA,hA]
  change E (-(K.symm (K p.1)),K (-(K.symm p.2)))= -(E p)
  have hp : (-(K.symm (K p.1)),K (-(K.symm p.2)))= -p :=
    Prod.ext (congrArg Neg.neg (K.symm_apply_apply p.1))
      ((K.map_neg (K.symm p.2)).trans (congrArg Neg.neg (K.apply_symm_apply p.2)))
  rw [hp,map_neg]

theorem bookPsiReconstructedEnd_metric
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt) (L₀ : Submodule ℝ V)
    (hL₀ : BookLagrangian Ω L₀) (L : BookTransverseLagrangians Ω L₀)
    (G : BookPositiveMetrics L₀) (p q : L₀×L.1) :
    let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
    Ω (bookPsiSplit L p) (bookPsiReconstructedEnd Ω L₀ hL₀ L G (bookPsiSplit L q)) =
      G.1 p.1 q.1+G.1 (K.symm p.2) (K.symm q.2) := by
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  dsimp only
  change Ω (bookPsiSplit L p) (bookPsiReconstructedEnd Ω L₀ hL₀ L G (bookPsiSplit L q)) =
      G.1 p.1 q.1+G.1 (K.symm p.2) (K.symm q.2)
  rw [bookPsiReconstructedEnd_apply_split]
  change Ω ((p.1 : V)+(p.2 : V)) (-(K.symm q.2 : V)+(K q.1 : V)) =
      G.1 p.1 q.1+G.1 (K.symm p.2) (K.symm q.2)
  have h₀ : Ω p.1 (K.symm q.2)=0 := hL₀.isotropic p.1 (K.symm q.2)
  have h₁ : Ω p.2 (K q.1)=0 := L.2.1.isotropic p.2 (K q.1)
  have h₂ : Ω p.1 (K q.1)=G.1 p.1 q.1 :=
    bookLagrangianMetricBridge_pair Ω L₀ hL₀ L G _ _
  have h₃ : Ω (K.symm q.2) p.2=G.1 (K.symm q.2) (K.symm p.2) := by
    calc
      Ω (K.symm q.2) p.2 = Ω (K.symm q.2) (K (K.symm p.2)) :=
        congrArg (fun l : L.1 => Ω (K.symm q.2) l) (K.apply_symm_apply p.2).symm
      _ = _ := bookLagrangianMetricBridge_pair Ω L₀ hL₀ L G _ _
  have h₄ : Ω p.2 (K.symm q.2)= -(G.1 (K.symm p.2) (K.symm q.2)) := by
    rw [←alt.neg_eq (K.symm q.2 : V) p.2,h₃,G.2.1 (K.symm q.2)]
  simp only [map_add,LinearMap.add_apply,map_neg,h₀,h₁,h₂,h₄,neg_neg,zero_add,add_zero]
  exact add_comm _ _

/-- Homework 9.2's actual inverse choice, proved compatible rather than assumed so. -/
def bookHomework9PsiInverse (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (L : BookTransverseLagrangians Ω L₀) (G : BookPositiveMetrics L₀) :
    BookCompatibleStructures Ω := by
  let E := bookPsiSplit L
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  let J := bookPsiReconstructedEnd Ω L₀ hL₀ L G
  have hM (p q : L₀×L.1) : Ω (E p) (J (E q))=
      G.1 p.1 q.1+G.1 (K.symm p.2) (K.symm q.2) :=
    bookPsiReconstructedEnd_metric Ω alt L₀ hL₀ L G p q
  refine ⟨J,?_,?_,?_⟩
  · rw [←sq]
    exact bookPsiReconstructedEnd_square Ω L₀ hL₀ L G
  · intro x y
    obtain ⟨p,rfl⟩ := E.surjective x
    obtain ⟨q,rfl⟩ := E.surjective y
    rw [hM p q,hM q p]
    exact congrArg₂ (·+·) (G.2.1 p.1 q.1) (G.2.1 (K.symm p.2) (K.symm q.2))
  · intro x hx
    obtain ⟨p,rfl⟩ := E.surjective x
    rw [hM p p]
    by_cases hp : p.1=0
    · have hq : p.2≠0 := by
        intro h
        have hz : p=0 := Prod.ext hp h
        exact hx (by rw [hz,map_zero])
      have hq' : K.symm p.2≠0 := by
        intro h
        apply hq
        exact K.symm.injective (h.trans K.symm.map_zero.symm)
      exact add_pos_of_nonneg_of_pos (G.nonnegative _) (G.2.2 _ hq')
    · exact add_pos_of_pos_of_nonneg (G.2.2 _ hp) (G.nonnegative _)

theorem bookHomework9PsiInverse_apply_L₀
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (L : BookTransverseLagrangians Ω L₀) (G : BookPositiveMetrics L₀) (x : L₀) :
    (bookHomework9PsiInverse Ω alt L₀ hL₀ L G).1 x=
      (bookLagrangianMetricBridge Ω L₀ hL₀ L G x : V) := by
  change bookPsiReconstructedEnd Ω L₀ hL₀ L G x=(bookLagrangianMetricBridge Ω L₀ hL₀ L G x : V)
  simpa only [bookPsiSplit_apply,Prod.fst,Prod.snd,map_zero,neg_zero,Submodule.coe_zero,
    add_zero,zero_add] using bookPsiReconstructedEnd_apply_split Ω L₀ hL₀ L G (x,0)

theorem bookHomework9PsiInverse_image
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (L : BookTransverseLagrangians Ω L₀) (G : BookPositiveMetrics L₀) :
    Submodule.map (bookHomework9PsiInverse Ω alt L₀ hL₀ L G).1 L₀=L.1 := by
  let J := bookHomework9PsiInverse Ω alt L₀ hL₀ L G
  let K := bookLagrangianMetricBridge Ω L₀ hL₀ L G
  have he (x : L₀) : J.1 x=(K x : V) := bookHomework9PsiInverse_apply_L₀ Ω alt L₀ hL₀ L G x
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    change J.1 (⟨x,hx⟩ : L₀)∈L.1
    rw [he]
    exact (K ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := K.surjective ⟨y,hy⟩
    exact Submodule.mem_map.mpr ⟨x,x.property,(he x).trans (congrArg Subtype.val hx)⟩

theorem bookHomework9PsiInverse_metricOn
    (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (L : BookTransverseLagrangians Ω L₀) (G : BookPositiveMetrics L₀) :
    bookCompatibleMetricOn (bookHomework9PsiInverse Ω alt L₀ hL₀ L G) L₀=G := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  rw [bookCompatibleMetricOn_apply,bookHomework9PsiInverse_apply_L₀]
  exact bookLagrangianMetricBridge_pair Ω L₀ hL₀ L G a x

#print axioms bookPsiReconstructedEnd_metric
#print axioms bookHomework9PsiInverse
#print axioms bookHomework9PsiInverse_image
#print axioms bookHomework9PsiInverse_metricOn
end CannasHarness.Smooth.HW09ActualPsi
