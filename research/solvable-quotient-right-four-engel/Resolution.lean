import Target
import Mathlib.GroupTheory.Finiteness

namespace RightFourEngel

private theorem finite_generating_support {G : Type*} [Group G] {s : Set G}
    {z : G} (hz : z ∈ Subgroup.closure s) :
    ∃ t : Set G, t.Finite ∧ t ⊆ s ∧ z ∈ Subgroup.closure t := by
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    exact ⟨{z}, Set.finite_singleton z, Set.singleton_subset_iff.mpr hz,
      Subgroup.subset_closure (Set.mem_singleton z)⟩
  | one =>
    exact ⟨∅, Set.finite_empty, Set.empty_subset _, one_mem _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨ta, fa, sa, ma⟩ := ha
    obtain ⟨tb, fb, sb, mb⟩ := hb
    exact ⟨ta ∪ tb, fa.union fb, Set.union_subset sa sb,
      mul_mem (Subgroup.closure_mono Set.subset_union_left ma)
        (Subgroup.closure_mono Set.subset_union_right mb)⟩
  | inv a _ ha =>
    obtain ⟨t, ft, st, mt⟩ := ha
    exact ⟨t, ft, st, inv_mem mt⟩

theorem map_engelWord {G H : Type*} [Group G] [Group H] (f : G →* H)
    (a x : G) (n : ℕ) : f (engelWord a x n) = engelWord (f a) (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelWord, map_mul, map_inv, ih]

private theorem nilpotent_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (h : H ≤ K) [Group.IsNilpotent K] : Group.IsNilpotent H :=
  (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe h)).mp inferInstance

private theorem local_nilpotence_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (h : locallyNilpotentGroup H) :
    locallyNilpotentGroup G := by
  intro S fS
  have hm : Group.IsNilpotent ((Subgroup.closure S).map f) := by
    rw [MonoidHom.map_closure]
    exact h _ (fS.image f)
  exact (Group.isNilpotent_congr ((Subgroup.closure S).equivMapOfInjective f hf)).mpr hm

theorem closure_locallyNilpotent_iff {G : Type*} [Group G] (s : Set G) :
    locallyNilpotentGroup (Subgroup.closure s) ↔
      ∀ t : Set G, t.Finite → t ⊆ s → Group.IsNilpotent (Subgroup.closure t) := by
  constructor
  · intro h t ft ht
    let N := Subgroup.closure s
    let u := N.subtype ⁻¹' t
    have hu : u.Finite := ft.preimage N.subtype_injective.injOn
    have he : N.subtype '' u = t := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        have hm : x ∈ N := Subgroup.subset_closure (ht hx)
        exact ⟨⟨x, hm⟩, hx, rfl⟩
    have hN : Group.IsNilpotent (Subgroup.closure u) := h u hu
    have e := (Subgroup.closure u).equivMapOfInjective N.subtype N.subtype_injective
    have hmap := (Group.isNilpotent_congr e).mp hN
    rw [MonoidHom.map_closure, he] at hmap
    exact hmap
  · classical
    intro h S fS
    have : Finite S := fS
    have chooseSupport (z : S) :
        ∃ t : Set G, t.Finite ∧ t ⊆ s ∧ (z.val : G) ∈ Subgroup.closure t :=
      finite_generating_support z.val.property
    choose t supports using chooseSupport
    let U := ⋃ z, t z
    have fU : U.Finite := Set.finite_iUnion (fun z => (supports z).1)
    have sU : U ⊆ s := Set.iUnion_subset (fun z => (supports z).2.1)
    have hle : (Subgroup.closure S).map (Subgroup.closure s).subtype ≤ Subgroup.closure U := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      let z : S := ⟨w, hw⟩
      exact Subgroup.closure_mono (Set.subset_iUnion t z) (supports z).2.2
    have : Group.IsNilpotent (Subgroup.closure U) := h U fU sU
    exact (Group.isNilpotent_congr
      ((Subgroup.closure S).equivMapOfInjective _ (Subgroup.closure s).subtype_injective)).mpr
      (nilpotent_of_le hle)

theorem finite_conjugate_witness :
    wishpool_target_prop ↔
      ∃ (G : Type) (_ : Group G) (a : G),
        (∀ x : G, engelWord a x 4 = 1) ∧
        ∃ t : Set G, t.Finite ∧ t ⊆ Group.conjugatesOfSet ({a} : Set G) ∧
          ¬ Group.IsNilpotent (Subgroup.closure t) := by
  classical
  constructor
  · rintro ⟨G, _, a, ha, hnormal⟩
    rw [Subgroup.normalClosure, closure_locallyNilpotent_iff] at hnormal
    push Not at hnormal
    exact ⟨G, inferInstance, a, ha, hnormal⟩
  · rintro ⟨G, _, a, ha, t, ht, hsub, hbad⟩
    refine ⟨G, inferInstance, a, ha, fun hnormal => hbad ?_⟩
    exact (closure_locallyNilpotent_iff _).mp hnormal t ht hsub

theorem finitely_generated_witness :
    wishpool_target_prop ↔
      ∃ (G : Type) (_ : Group G), Group.FG G ∧
        ∃ a : G, (∀ x : G, engelWord a x 4 = 1) ∧
          ¬ locallyNilpotentGroup (Subgroup.normalClosure ({a} : Set G)) := by
  constructor
  · intro h
    obtain ⟨G, _, a, ha, t, ht, hsub, hbad⟩ := finite_conjugate_witness.mp h
    have : Finite t := ht
    have existsConjugator (x : t) : ∃ g : G, g * a * g⁻¹ = x := by
      obtain ⟨b, hb, hc⟩ := Group.mem_conjugatesOfSet_iff.mp (hsub x.property)
      have hba : b = a := Set.mem_singleton_iff.mp hb
      subst b
      exact isConj_iff.mp hc
    choose g hg using existsConjugator
    let S : Set G := insert a (Set.range g)
    let K := Subgroup.closure S
    have hS : S.Finite := (Set.finite_range g).insert a
    have hK : Group.FG K :=
      (Group.fg_iff_subgroup_fg K).mpr ((Subgroup.fg_iff K).mpr ⟨S, rfl, hS⟩)
    let aK : K := ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩
    have haK (x : K) : engelWord aK x 4 = 1 := by
      apply K.subtype_injective
      rw [map_engelWord, map_one]
      exact ha x
    refine ⟨K, inferInstance, hK, aK, haK, fun hlocal => hbad ?_⟩
    let N := Subgroup.normalClosure ({aK} : Set K)
    have hsubN : Subgroup.closure t ≤ N.map K.subtype := by
      rw [Subgroup.closure_le]
      intro x hx
      let tx : t := ⟨x, hx⟩
      let kx : K := ⟨g tx, Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨tx, rfl⟩)⟩
      refine ⟨kx * aK * kx⁻¹, Subgroup.conjugatesOfSet_subset_normalClosure ?_, hg tx⟩
      exact Group.mem_conjugatesOfSet_iff.mpr ⟨aK, by simp, isConj_iff.mpr ⟨kx, rfl⟩⟩
    let e := N.equivMapOfInjective K.subtype K.subtype_injective
    let f : Subgroup.closure t →* N :=
      e.symm.toMonoidHom.comp (Subgroup.inclusion hsubN)
    have hf : Function.Injective f :=
      e.symm.injective.comp (Subgroup.inclusion_injective hsubN)
    have hlocal' := local_nilpotence_of_injective f hf hlocal
    obtain ⟨T, hT, hfinite⟩ :=
      Group.fg_iff.mp ((Group.fg_iff_subgroup_fg (Subgroup.closure t)).mpr
        ((Subgroup.fg_iff _).mpr ⟨t, rfl, ht⟩))
    have htop := hlocal' T hfinite
    rw [hT] at htop
    exact Group.isNilpotent_top.mp htop
  · rintro ⟨G, _, _, a, ha, hbad⟩
    exact ⟨G, inferInstance, a, ha, hbad⟩

end RightFourEngel

#print axioms RightFourEngel.finite_conjugate_witness
#print axioms RightFourEngel.finitely_generated_witness
