# sagrep esa 第一版（2026-12-12，Kit）
结论：esa 当前子集无任何 IO 面，sagrep 规格无法实现。
实测：init:get_plain_arguments/file:read_file/io:get_line/file:list_dir/os:getenv 全 ERLSA-4010。
搜索核心单串版 core2.esa 发射成功；字符串列表版发射器 panic 已修为响亮拒 4012。
对拍/八格：无可执行程序，无法测。
