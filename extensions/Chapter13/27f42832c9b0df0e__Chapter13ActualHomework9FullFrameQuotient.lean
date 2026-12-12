import CannasHarness.Chapter13ActualHomework9FrameTopology

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7400000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable (Ω : LinearMap.BilinForm ℝ V)

theorem bookLagrangian_twiceFinrank (hN : Ω.Nondegenerate) (L : Submodule ℝ V)
    (hL : BookLagrangian Ω L) : finrank ℝ L+finrank ℝ L=finrank ℝ V := by
  have hinj : Injective Ω.flip := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply hN.2
    intro y
    exact congrArg (fun f : Module.Dual ℝ V => f y) (LinearMap.mem_ker.mp hx)
  let e : V ≃ₗ[ℝ] Module.Dual ℝ V :=
    LinearMap.linearEquivOfInjective Ω.flip hinj Subspace.dual_finrank_eq.symm
  have he : L.map e.toLinearMap=L.dualAnnihilator := by
    ext f
    obtain ⟨x,rfl⟩ := e.surjective f
    constructor
    · intro hm
      obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp hm
      have hyx : y=x := e.injective heq
      exact (L.mem_dualAnnihilator (e x)).mpr ((hL x).mp (hyx ▸ hy))
    · intro hd
      exact Submodule.mem_map.mpr ⟨x,(hL x).mpr ((L.mem_dualAnnihilator (e x)).mp hd),rfl⟩
  have hm := (Submodule.equivMapOfInjective e.toLinearMap e.injective L).finrank_eq
  rw [he] at hm
  calc
    _ = finrank ℝ L+finrank ℝ L.dualAnnihilator := congrArg (fun n => finrank ℝ L+n) hm
    _ = _ := Subspace.finrank_add_finrank_dualAnnihilator_eq L

variable (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀)
variable (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)

/-- The two column blocks actually parameterize all linear frames, not only
the frames that are already graph-normalized. -/
theorem bookFrameMap_surj :
    Surjective (fun F : Matrix ι ι ℝ × Matrix ι ι ℝ =>
      bookFrameMap Ω L₀ h₀ R hR b F.1 F.2) := by
  intro f
  let e := L₀.prodEquivOfIsCompl R.1 R.2
  let p := e.symm.toLinearMap.comp f
  let A := bookSlopeMatrix Ω L₀ h₀ R hR b ((LinearMap.fst ℝ L₀ R.1).comp p)
  let B := LinearMap.toMatrix b b ((LinearMap.snd ℝ L₀ R.1).comp p)
  refine ⟨(A,B),?_⟩
  apply LinearMap.ext
  intro x
  change e ((bookSlopeMatrix Ω L₀ h₀ R hR b).symm A x,
    (LinearMap.toMatrix b b).symm B x)=f x
  simp only [A,B,Equiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,Prod.eta]
  exact e.apply_symm_apply (f x)

theorem bookLagFrameRange_surj (hN : Ω.Nondegenerate) :
    Surjective (bookLagFrameRange Ω L₀ h₀ R hR b) := by
  intro L
  have hr := bookLagrangian_twiceFinrank Ω hN R.1 hR
  have hL := bookLagrangian_twiceFinrank Ω hN L.1 L.2
  have hd : finrank ℝ R.1=finrank ℝ L.1 := by omega
  let e := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd).some
  obtain ⟨F,hF⟩ := bookFrameMap_surj Ω L₀ h₀ R hR b (L.1.subtype.comp e.toLinearMap)
  change bookFrameMap Ω L₀ h₀ R hR b F.1 F.2 = L.1.subtype.comp e.toLinearMap at hF
  have hrange : LinearMap.range (bookFrameMap Ω L₀ h₀ R hR b F.1 F.2)=L.1 := by
    rw [hF,LinearMap.range_comp_of_range_eq_top _ e.range,Submodule.range_subtype]
  exact ⟨⟨F,hrange.symm ▸ L.2⟩,Subtype.ext hrange⟩

theorem bookGenuineLagFrames_injective (hN : Ω.Nondegenerate)
    (F : BookLagFrames Ω L₀ h₀ R hR b) :
    Injective (bookFrameMap Ω L₀ h₀ R hR b F.1.1 F.1.2) := by
  let f := bookFrameMap Ω L₀ h₀ R hR b F.1.1 F.1.2
  have hr := bookLagrangian_twiceFinrank Ω hN R.1 hR
  have hL := bookLagrangian_twiceFinrank Ω hN f.range F.2
  have hd : finrank ℝ R.1=finrank ℝ f.range := by omega
  have hf : Injective f.rangeRestrict :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
      (by
        intro x
        obtain ⟨y,hy⟩ := LinearMap.mem_range.mp x.property
        exact ⟨y,Subtype.ext hy⟩)
  intro x y hxy
  apply hf
  exact Subtype.ext hxy

theorem bookLagFrameRange_quotient (hN : Ω.Nondegenerate) :
    @IsQuotientMap (BookLagFrames Ω L₀ h₀ R hR b) (BookGrassmannLagrangians Ω)
      inferInstance (bookGrassmannFrameTopology Ω L₀ h₀ R hR b)
      (bookLagFrameRange Ω L₀ h₀ R hR b) := by
  letI : TopologicalSpace (BookGrassmannLagrangians Ω) := bookGrassmannFrameTopology Ω L₀ h₀ R hR b
  exact ⟨⟨rfl⟩,bookLagFrameRange_surj Ω L₀ h₀ R hR b hN⟩

#print axioms bookLagrangian_twiceFinrank
#print axioms bookFrameMap_surj
#print axioms bookGenuineLagFrames_injective
#print axioms bookLagFrameRange_quotient
end CannasHarness.Smooth.HW09ActualPsi
