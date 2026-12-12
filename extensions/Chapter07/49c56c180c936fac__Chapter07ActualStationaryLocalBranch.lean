import CannasHarness.Chapter07ActualNearestStationarity

/-! The native IFT at a point of an actual immersion gives a
smooth stationary branch on one true open neighborhood, not merely
smoothness at the center. Shrinking is over the actual open set of
invertible derivatives, and local stationary uniqueness is retained. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualStationaryLocalBranch
open Chapter07ActualNearestStationarity
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Dul" => (F→L[ℝ]ℝ)

def stationaryGraph (g : F→E) (q : E×F) : E×Dul :=
  (q.1,stationaryCovector g q)

def stationaryGraphBlock (L : F→L[ℝ]E) : (E×F)→L[ℝ] (E×Dul) :=
  (ContinuousLinearMap.fst ℝ E F).prod
    ((ambientPairing L).comp ((L.comp (ContinuousLinearMap.snd ℝ E F))-ContinuousLinearMap.fst ℝ E F))

theorem stationaryGraphBlock_apply (L : F→L[ℝ]E) (p : E×F) :
    stationaryGraphBlock L p=(p.1,gram L p.2-ambientPairing L p.1) := by
  change (p.1,ambientPairing L (L p.2-p.1))=_
  rw [map_sub]
  rfl

theorem stationaryGraph_hasFDerivAt_base {g : F→E} {x : F} (hg : ContDiffAt ℝ ∞ g x) :
    HasFDerivAt (stationaryGraph g) (stationaryGraphBlock (fderiv ℝ g x)) (g x,x) :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.prodMk (stationaryCovector_hasFDerivAt_base hg)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem stationaryGraphBlock_bijective {L : F→L[ℝ]E} (hL : Injective L) :
    Bijective (stationaryGraphBlock L) := by
  constructor
  · intro a b hab
    rw [stationaryGraphBlock_apply,stationaryGraphBlock_apply] at hab
    have hp := congrArg Prod.fst hab
    have hq := congrArg Prod.snd hab
    change a.1=b.1 at hp
    change gram L a.2-ambientPairing L a.1=gram L b.2-ambientPairing L b.1 at hq
    rw [hp,sub_left_inj] at hq
    exact Prod.ext hp (gram_injective hL hq)
  · rintro ⟨q,ξ⟩
    let C := gramEquiv hL
    let y := C.symm (ξ+ambientPairing L q)
    refine ⟨(q,y),?_⟩
    rw [stationaryGraphBlock_apply]
    change (q,C y-ambientPairing L q)=(q,ξ)
    simp [y]

def stationaryGraphEquiv {L : F→L[ℝ]E} (hL : Injective L) : (E×F) ≃L[ℝ] (E×Dul) := by
  letI : FiniteDimensional ℝ Dul := (gramEquiv hL).toLinearEquiv.finiteDimensional
  exact (LinearEquiv.ofBijective (stationaryGraphBlock L).toLinearMap
    (stationaryGraphBlock_bijective hL)).toContinuousLinearEquiv

/- Every point in the same real open branch has genuine smoothness,
and true local stationary solutions agree with that branch. -/
theorem exists_actual_smooth_stationary_branch
    (g : F→E) (D : Set F) (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    (x : F) (hx : x∈D) (hL : Injective (fderiv ℝ g x)) :
    ∃ (O : Set E) (V : Set F) (r : E→F),
      IsOpen O ∧ g x∈O ∧ IsOpen V ∧ x∈V ∧ V⊆D ∧ ContDiffOn ℝ ∞ r O ∧
      (∀q∈O,r q∈D) ∧ r (g x)=x ∧
      ∀q∈O,∀y∈V,stationaryCovector g (q,y)=0→y=r q := by
  letI : FiniteDimensional ℝ Dul := (gramEquiv hL).toLinearEquiv.finiteDimensional
  let X := stationaryGraph g
  let P := (univ : Set E)×ˢD
  let p := (g x,x)
  have hP : IsOpen P := isOpen_univ.prod hD
  have hp : p∈P := ⟨mem_univ _,hx⟩
  have hX : ContDiffOn ℝ ∞ X P :=
    contDiff_fst.contDiffOn.prodMk (stationaryCovector_contDiffOn hD hg)
  have hXa : ContDiffAt ℝ ∞ X p := hX.contDiffAt (hP.mem_nhds hp)
  let J := stationaryGraphEquiv hL
  have hJ : HasFDerivAt X (J : (E×F)→L[ℝ] E×Dul) p :=
    stationaryGraph_hasFDerivAt_base (hg.contDiffAt (hD.mem_nhds hx))
  let e := hXa.toOpenPartialHomeomorph X hJ (by simp)
  have heP : p∈e.source := hXa.mem_toOpenPartialHomeomorph_source hJ (by simp)
  let R := P∩(fderiv ℝ X)⁻¹' range ((↑) : ((E×F)≃L[ℝ] E×Dul)→_)
  have hR : IsOpen R :=
    (hX.continuousOn_fderiv_of_isOpen hP (by simp)).isOpen_inter_preimage hP
      ContinuousLinearEquiv.isOpen
  have hpR : p∈R := ⟨hp,⟨J,hJ.fderiv.symm⟩⟩
  let C := e.restrOpen R hR
  have hpC : p∈C.source := ⟨heP,hpR⟩
  have hC : (C : E×F→E×Dul)=X := rfl
  have hCp : C p=(g x,0) := by rw [hC]; simp [X,p,stationaryGraph]
  have hTarget : (g x,0)∈C.target := hCp ▸ C.map_source hpC
  have hCi : ContDiffOn ℝ ∞ C.symm C.target := by
    intro z hz
    have hs := C.map_target hz
    have hsP : C.symm z∈P := hs.2.1
    obtain ⟨T,hT⟩:=hs.2.2
    have hf : ContDiffAt ℝ ∞ C (C.symm z) := hC.symm ▸ hX.contDiffAt (hP.mem_nhds hsP)
    have hd : HasFDerivAt C (T : (E×F)→L[ℝ] E×Dul) (C.symm z) := by
      rw [hC,hT]
      exact (hX.contDiffAt (hP.mem_nhds hsP)).differentiableAt (by simp) |>.hasFDerivAt
    exact (C.contDiffAt_symm hz hd hf).contDiffWithinAt
  obtain ⟨O₀,V,hO₀,hxO₀,hV,hxV,hRect⟩:=mem_nhds_prod_iff'.mp (C.open_source.mem_nhds hpC)
  let j : E→E×Dul := fun q=>(q,0)
  let O := O₀∩j⁻¹' C.target
  let r : E→F := fun q=>(C.symm (j q)).2
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hO : IsOpen O := hO₀.inter (C.open_target.preimage hj.continuous)
  have hxO : g x∈O := ⟨hxO₀,hTarget⟩
  have hVD : V⊆D := fun y hy=>(hRect (show (g x,y)∈O₀×ˢV from ⟨hxO₀,hy⟩)).2.1.2
  have hr : ContDiffOn ℝ ∞ r O :=
    contDiff_snd.comp_contDiffOn (hCi.comp hj.contDiffOn (fun _ h=>h.2))
  refine ⟨O,V,r,hO,hxO,hV,hxV,hVD,hr,?_,?_,?_⟩
  · intro q hq
    exact (C.map_target hq.2).2.1.2
  · exact congrArg Prod.snd ((congrArg C.symm hCp).symm.trans (C.left_inv hpC))
  · intro q hq y hy hz
    have hyS := hRect (show (q,y)∈O₀×ˢV from ⟨hq.1,hy⟩)
    have heq : C (q,y)=j q := by rw [hC]; change (q,stationaryCovector g (q,y))=(q,0); rw [hz]
    exact (congrArg Prod.snd ((congrArg C.symm heq).symm.trans (C.left_inv hyS))).symm

#print axioms stationaryGraphBlock_bijective
#print axioms exists_actual_smooth_stationary_branch
end CannasHarness.Chapter07ActualStationaryLocalBranch

