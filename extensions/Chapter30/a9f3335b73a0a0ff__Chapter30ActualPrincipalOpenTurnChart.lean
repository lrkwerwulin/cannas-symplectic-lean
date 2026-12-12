import CannasHarness.Chapter30ActualBookCircleOpenTurn
import CannasHarness.Chapter30ActualBookCircleFundamental
import CannasHarness.Chapter30ActualPrincipalQuotientDiffeomorphism

/-! Actual native full-turn charts of an original principal
circle bundle. The seam is exactly the actual local section.
Neither a supplied angle coordinate nor a supplied quotient
atlas is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

section Transfer
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]

/-- Actual one-point-cut complement in the marked group. -/
def actualMarkedCircleCut (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] :
    Opens G := ⟨({(1:G)} : Set G)ᶜ,isClosed_singleton.isOpen_compl⟩

def actualMarkedCircleCutDiffeomorphism (j : ActualBookCircleMarking G) :
    Diffeomorph IC IR actualBookCircleCut (actualMarkedCircleCut G) ∞ := by
  let f : actualBookCircleCut→actualMarkedCircleCut G := fun z => ⟨j.diffeo z,by
    intro h
    exact z.2 (j.diffeo.injective (h.trans j.preserves_one.symm))⟩
  let g : actualMarkedCircleCut G→actualBookCircleCut := fun q => ⟨j.diffeo.symm q,by
    intro h
    have he : j.diffeo (j.diffeo.symm q)=j.diffeo 1 :=
      congrArg (fun p : Circle => j.diffeo p) h
    rw [j.diffeo.apply_symm_apply,j.preserves_one] at he
    exact q.2 he⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro z
    exact Subtype.ext (j.diffeo.symm_apply_apply (z:Circle))
  · intro z
    exact Subtype.ext (j.diffeo.apply_symm_apply (z:G))
  · exact (ContMDiff.subtypeVal_comp_iff (actualMarkedCircleCut G) f).mp
      (j.diffeo.contMDiff.comp contMDiff_subtype_val)
  · exact (ContMDiff.subtypeVal_comp_iff actualBookCircleCut g).mp
      (j.diffeo.symm.contMDiff.comp contMDiff_subtype_val)

def actualMarkedOpenTurn (j : ActualBookCircleMarking G) :
    Diffeomorph IR IR actualBookOpenTurn (actualMarkedCircleCut G) ∞ :=
  actualBookOpenTurnDiffeomorphism.trans (actualMarkedCircleCutDiffeomorphism j)

theorem actual_marked_open_turn_value (j : ActualBookCircleMarking G) (t : actualBookOpenTurn) :
    (actualMarkedOpenTurn j t:G)=j.exp (t:ℝ) := rfl

end Transfer

section Principal
variable {G F H Z B : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IP" => ModelWithCorners.prod IB IR

/-- An original full turn over a true local base patch gives an
actual diffeomorphism to the chart region minus the section. The
forward map is exactly the given action and the given normalized
curve. In particular its projection is the original base point. -/
theorem actual_native_principal_open_turn
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (b : B) :
    ∃ (U : Opens B) (V : Opens Z) (s : U→Z)
      (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞),
      b∈U ∧ ContMDiff IB IZ ∞ s ∧
      (∀ y : U, π (s y)=(y:B)) ∧
      (∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1)) ∧
      (∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B)) ∧
      (∀ (z : Z) (hz : π z∈U), z∉V ↔ z=s ⟨π z,hz⟩) := by
  obtain ⟨U₀,hU,hb,e,hsrc,htgt,hF,hI,hBase,hAction⟩ := hπ.locally_trivial b
  let U : Opens B := ⟨U₀,hU⟩
  let C := actualMarkedCircleCut G
  let V : Opens Z := ⟨e.source ∩ (fun z : Z => (e z).2) ⁻¹' C,
    (continuous_snd.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source C.2⟩
  let angle := actualMarkedOpenTurn j
  let s : U→Z := fun y => e.symm (y,1)
  have hsT (y : U) : ((y:B),(1:G))∈e.target := by rw [htgt]; exact ⟨y.2,trivial⟩
  have hsS (y : U) : s y∈e.source := e.map_target (hsT y)
  have hSe (y : U) : e (s y)=((y:B),1) := e.right_inv (hsT y)
  have hs (y : U) : π (s y)=(y:B) := (hBase _ (hsS y)).symm.trans (congrArg Prod.fst (hSe y))
  have hSm : ContMDiff IB IZ ∞ s :=
    hI.comp_contMDiff (contMDiff_subtype_val.prodMk contMDiff_const) hsT
  let a : U×actualBookOpenTurn→ B×G := fun q => (q.1,(angle q.2:G))
  have haT (q : U×actualBookOpenTurn) : a q∈e.target := by rw [htgt]; exact ⟨q.1.2,trivial⟩
  have ha : ContMDiff IP IP ∞ a :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk
      (contMDiff_subtype_val.comp (angle.contMDiff.comp contMDiff_snd))
  let f : U×actualBookOpenTurn→V := fun q => ⟨e.symm (a q),by
    refine ⟨e.map_target (haT q),?_⟩
    change (e (e.symm (a q))).2∈C
    rw [e.right_inv (haT q)]
    exact (angle q.2).2⟩
  have hf : ContMDiff IP IZ ∞ f :=
    (ContMDiff.subtypeVal_comp_iff V f).mp (hI.comp_contMDiff ha haT)
  have hVT (z : V) : e (z:Z)∈e.target := e.map_source z.2.1
  have hVU (z : V) : (e (z:Z)).1∈U := by
    have h := hVT z
    rw [htgt] at h
    exact h.1
  let gB : V→U := fun z => ⟨(e (z:Z)).1,hVU z⟩
  let gC : V→C := fun z => ⟨(e (z:Z)).2,z.2.2⟩
  have hE : ContMDiff IZ IP ∞ (e ∘ (Subtype.val : V→Z)) :=
    hF.comp_contMDiff contMDiff_subtype_val (fun z => z.2.1)
  have hgB : ContMDiff IZ IB ∞ gB := (ContMDiff.subtypeVal_comp_iff U gB).mp (contMDiff_fst.comp hE)
  have hgC : ContMDiff IZ IR ∞ gC := (ContMDiff.subtypeVal_comp_iff C gC).mp (contMDiff_snd.comp hE)
  let g : V→U×actualBookOpenTurn := fun z => (gB z,angle.symm (gC z))
  have hg : ContMDiff IZ IP ∞ g := hgB.prodMk (angle.symm.contMDiff.comp hgC)
  have hGF (q : U×actualBookOpenTurn) : g (f q)=q := by
    have he : e (f q:Z)=a q := e.right_inv (haT q)
    have heB : gB (f q)=q.1 := Subtype.ext (congrArg Prod.fst he)
    have heC : gC (f q)=angle q.2 := Subtype.ext (congrArg Prod.snd he)
    exact Prod.ext heB (by change angle.symm (gC (f q))=q.2; rw [heC,angle.symm_apply_apply])
  have hFG (z : V) : f (g z)=z := by
    apply Subtype.ext
    change e.symm (a (g z))=(z:Z)
    have he : a (g z)=e (z:Z) := by
      refine Prod.ext ?_ ?_
      · rfl
      · change (angle (angle.symm (gC z)):G)=(e (z:Z)).2
        rw [angle.apply_symm_apply]
    rw [he,e.left_inv z.2.1]
  let d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞ := ⟨⟨f,g,hGF,hFG⟩,hf,hg⟩
  have hProj (q : U×actualBookOpenTurn) : π (d q:Z)=(q.1:B) := by
    change π (f q:Z)=(q.1:B)
    exact (hBase _ (f q).2.1).symm.trans (congrArg Prod.fst (e.right_inv (haT q)))
  have hEq (q : U×actualBookOpenTurn) :
      (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1) := by
    let p := φ.action (j.exp (q.2:ℝ)) (s q.1)
    have hp : p∈e.source := by
      rw [hsrc]
      change π p∈U₀
      change π (φ.action (j.exp (q.2:ℝ)) (s q.1))∈U₀
      rw [actual_principal_projection_action hπ,hs]
      exact q.1.2
    have hEP : e p=a q := by
      apply Prod.ext
      · change (e p).1=(q.1:B)
        rw [hBase _ hp]
        change π (φ.action (j.exp (q.2:ℝ)) (s q.1))=_
        rw [actual_principal_projection_action hπ,hs]
      · change (e (φ.action (j.exp (q.2:ℝ)) (s q.1))).2=(angle q.2:G)
        rw [hAction _ (hsS q.1),hSe,mul_one]
        exact (actual_marked_open_turn_value j q.2).symm
    change e.symm (a q)=p
    rw [←hEP,e.left_inv hp]
  refine ⟨U,V,s,d,hb,hSm,hs,hEq,hProj,?_⟩
  intro z hz
  have hzS : z∈e.source := by rw [hsrc]; exact hz
  have heB : (e z).1=π z := hBase _ hzS
  constructor
  · intro h
    have heG : (e z).2=1 := by
      by_contra hh
      exact h ⟨hzS,hh⟩
    have he : e z=(π z,1) := Prod.ext heB heG
    change z=e.symm (π z,1)
    rw [←he,e.left_inv hzS]
  · intro h hzV
    have he : e z=(π z,1) := (congrArg (fun x : Z => e x) h).trans (hSe ⟨π z,hz⟩)
    exact hzV.2 (congrArg Prod.snd he)

end Principal

#print axioms actualMarkedCircleCutDiffeomorphism
#print axioms actualMarkedOpenTurn
#print axioms actual_native_principal_open_turn
end CannasHarness.Smooth.Ch30BookCircle
