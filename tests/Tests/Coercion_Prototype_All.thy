theory Coercion_Prototype_All
  imports
    Coercion_Prototype_Test
    Coercion_Prototype_Test2
    Coercion_Prototype_Check
    Coercion_Prototype_R4_CM
    Coercion_Prototype_R4_Definition
    Coercion_Prototype_R4_Fun
    Coercion_Prototype_R4_Pattern
    Coercion_Prototype_R4_Precheck
    Coercion_Prototype_Merge
    Coercion_Cycle_Below
    Coercion_Prototype_R4_Ereal
    Coercion_Prototype_R5_Waiting
    Coercion_Prototype_R5_Merge_Cycle
    Coercion_Prototype_R5_Headset
    Coercion_Prototype_R5_Class
    Coercion_Prototype_Variables
    Coercion_Prototype_Path
    Coercion_Prototype_Order
    Coercion_Prototype_T14_Counts
    Coercion_Prototype_T14_Check
    Coercion_Prototype_T11
    Coercion_Prototype_T16
    Coercion_Census
    Coercion_Loss
    Coercion_Loss_Census3
    Coercion_Loss_Census3_Ereal
    Coercion_Loss_Census3_Defs
    Coercion_Redesign_Mechanism
    Coercion_Redesign_Binders
    Coercion_Redesign_Fun
    Coercion_Redesign_Ereal
    Coercion_Redesign_Guard
    Coercion_Redesign_Events
    Coercion_Errors
    Coercion_Tools
begin

text \<open>Every test on \<open>Complex_Main\<close>.  The two tests on \<open>Main\<close> (\<open>Coercion_Prototype_R4_Main\<close>,
  \<open>Coercion_Prototype_R4_Examples\<close>) are in a session of their own: stock cannot merge their map
  function of \<open>fun\<close> with the one of \<open>Complex_Main\<close>.\<close>

text \<open>The header option of \<open>Coercion_Prototype_R4_Definition\<close> does not reach this theory, which
  imports it: the default holds here.\<close>

ML_val \<open>\<^assert> (Config.get \<^context> Coercion_Inference.coercion_legacy)\<close>

end
